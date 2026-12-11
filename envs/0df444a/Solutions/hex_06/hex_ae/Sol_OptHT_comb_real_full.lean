-- Prove2me | solution 1 for OptHT.comb_real_full
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-11T12:32:10.529143+00:00
-- url     : https://prove2.me/submissions/0e873620-1753-42a6-bd2b-748a836d1fc5

import Mathlib
import Definitions.hex_23.hex_dd.Def_GirvingAKS_Seiferas
import Definitions.hex_fb.hex_27.Def_OblivCircuit
import Definitions.hex_6e.hex_7f.Def_OblivHT
import Definitions.hex_fb.hex_11.Def_OblivHT2
import Definitions.hex_4f.hex_5a.Def_OblivHTSpec
import Definitions.hex_76.hex_60.Def_OblivRAM
import Definitions.hex_57.hex_df.Def_OptBins
import Definitions.hex_50.hex_15.Def_OptCompact
import Definitions.hex_42.hex_01.Def_OptShuffle
import Definitions.hex_9e.hex_cc.Def_CombHT
import Theorems.hex_22.hex_da.Thm_OptCompact_tight_compaction
import Theorems.hex_c2.hex_7b.Thm_OptShuffle_intersperse_rd
import Theorems.hex_9b.hex_c0.Thm_OptHT_comb_real_hyb
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w K K' : ℕ}
variable (hK : K ≤ K')
theorem rd_ext (r' : Regs w K') (r : Regs w K) : rd hK (ext r' r) = r := by
  funext i; simp [rd, ext, i.isLt]
theorem ext_ext (r' : Regs w K') (r1 r2 : Regs w K) : ext (ext r' r1) r2 = ext r' r2 := by
  funext i; simp only [ext]; split_ifs <;> rfl
theorem ext_rd (r' : Regs w K') : ext r' (rd hK r') = r' := by
  funext i; simp only [ext, rd]; split_ifs <;> rfl
theorem ext_lo (r' : Regs w K') (r : Regs w K) (i : Fin (K' + 3)) (hi : (i : ℕ) < 3) :
    ext r' r i = r ⟨i, by omega⟩ := by
  simp only [ext]; rw [dif_pos (by omega)]
end CombX.Wrap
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
theorem close_mono {α : Type*} {p q : PMF α} {ε ε' : ℝ} (h : Close p q ε) (hε : ε ≤ ε') :
    Close p q ε' := fun E => (h E).trans hε
theorem close_trans {α : Type*} {p q r : PMF α} {ε δ : ℝ} (h1 : Close p q ε) (h2 : Close q r δ) :
    Close p r (ε + δ) := by
  intro E
  calc _ = |((p.toOuterMeasure E).toReal - (q.toOuterMeasure E).toReal)
            + ((q.toOuterMeasure E).toReal - (r.toOuterMeasure E).toReal)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (h1 E) (h2 E)
namespace Machine
theorem run_succ_halt (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    (h : M.step r = .halt) : M.run O (f + 1) r m = PMF.pure (some (r, m, [])) := by
  simp [Machine.run, h]
theorem run_succ_read (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {nx : Word w → Regs w K} (h : M.step r = .read a nx) :
    M.run O (f + 1) r m =
      (M.run O f (nx (m a)) m).map (Option.map fun x => (x.1, x.2.1, (false, a) :: x.2.2)) := by
  rw [Machine.run, h]
theorem run_succ_write (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {a : ℕ} {v : Word w} {nx : Regs w K} (h : M.step r = .write a v nx) :
    M.run O (f + 1) r m =
      (M.run O f nx (Function.update m a v)).map
        (Option.map fun x => (x.1, x.2.1, (true, a) :: x.2.2)) := by
  rw [Machine.run, h]
theorem run_succ_query (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {x : Fin 3 → Word w} {nx : Word w → Regs w K} (h : M.step r = .query x nx) :
    M.run O (f + 1) r m = M.run O f (nx (O x)) m := by
  rw [Machine.run, h]
theorem run_succ_sample (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {k : ℕ} {hk : 0 < k} {nx : Fin k → Regs w K} (h : M.step r = .sample k hk nx) :
    M.run O (f + 1) r m =
      haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      (PMF.uniformOfFintype (Fin k)).bind fun i => M.run O f (nx i) m := by
  rw [Machine.run, h]
theorem run_succ_skip (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    {hk : 0 < 1} {nx : Fin 1 → Regs w K} (h : M.step r = .sample 1 hk nx) :
    M.run O (f + 1) r m = M.run O f (nx 0) m := by
  rw [run_succ_sample M O f r m h]
  have : PMF.uniformOfFintype (Fin 1) = PMF.pure 0 := by
    ext i; fin_cases i; simp
  rw [this, PMF.pure_bind]
theorem run_mono (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w), none ∉ (M.run O f r m).support →
      ∀ f', f ≤ f' → M.run O f' r m = M.run O f r m := by
  intro f
  induction f with
  | zero => intro r m h; simp [Machine.run] at h
  | succ f ih =>
    intro r m h f' hf'
    obtain ⟨g, rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hfg : f ≤ g := by omega
    cases hs : M.step r with
    | halt => rw [run_succ_halt M O _ r m hs, run_succ_halt M O _ r m hs]
    | read a nx =>
      rw [run_succ_read M O _ r m hs] at h ⊢
      rw [run_succ_read M O _ r m hs, ih _ _ (by
        intro hn; apply h
        simp only [PMF.support_map, Set.mem_image]
        exact ⟨none, hn, rfl⟩) g hfg]
    | write a v nx =>
      rw [run_succ_write M O _ r m hs] at h ⊢
      rw [run_succ_write M O _ r m hs, ih _ _ (by
        intro hn; apply h
        simp only [PMF.support_map, Set.mem_image]
        exact ⟨none, hn, rfl⟩) g hfg]
    | sample k hk nx =>
      rw [run_succ_sample M O _ r m hs] at h ⊢
      rw [run_succ_sample M O _ r m hs]
      congr 1; funext i
      exact ih _ _ (by
        intro hn; apply h
        simp only [PMF.mem_support_bind_iff]
        exact ⟨i, by simp, hn⟩) g hfg
    | query x nx =>
      rw [run_succ_query M O _ r m hs] at h ⊢
      rw [run_succ_query M O _ r m hs]
      exact ih _ _ h g hfg
end Machine
end OblivRAMLib
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K : ℕ}
namespace Machine
def appendOut (t1 : Trace) : Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, x.2.1, t1 ++ x.2.2)
variable (M1 M2 : Machine w K) (pc : Fin (K + 3)) (c1 c2 : Word w) (O : Oracle w)
end Machine
end OblivRAMLib
end
section
set_option autoImplicit false
namespace CombX.Call
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap
variable {w : ℕ}
theorem cnt_lt (r : Regs w 990) : cnt r < 2 ^ w * 2 ^ w := by
  unfold cnt
  have h1 := (r iHi).isLt
  have h2 := (r iLo).isLt
  calc (r iHi).val * 2 ^ w + (r iLo).val < (r iHi).val * 2 ^ w + 2 ^ w := by omega
    _ = ((r iHi).val + 1) * 2 ^ w := by ring
    _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ h1
theorem iLo_ne_iHi : iLo ≠ iHi := by decide
theorem cnt_setCnt (r : Regs w 990) (x : ℕ) (hx : x < 2 ^ w * 2 ^ w) : cnt (setCnt r x) = x := by
  unfold cnt setCnt
  rw [Function.update_self, Function.update_of_ne iLo_ne_iHi, Function.update_self]
  simp only [Word.ofNat]
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have : x / 2 ^ w < 2 ^ w := (Nat.div_lt_iff_lt_mul hp).mpr hx
  rw [Nat.mod_eq_of_lt this]
  exact Nat.div_add_mod' x (2 ^ w)
theorem setCnt_cnt (r : Regs w 990) : setCnt r (cnt r) = r := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have hlo : (r iLo).val < 2 ^ w := (r iLo).isLt
  have hhi : (r iHi).val < 2 ^ w := (r iHi).isLt
  have e1 : cnt r % 2 ^ w = (r iLo).val := by
    unfold cnt; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
  have e2 : cnt r / 2 ^ w = (r iHi).val := by
    unfold cnt; rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hlo, Nat.add_zero]
  funext i
  unfold setCnt
  by_cases h1 : i = iHi
  · subst h1; rw [Function.update_self]; apply Fin.ext; simp only [Word.ofNat]
    rw [e2, Nat.mod_eq_of_lt hhi]
  · rw [Function.update_of_ne h1]
    by_cases h2 : i = iLo
    · subst h2; rw [Function.update_self]; apply Fin.ext; simp only [Word.ofNat]; rw [e1]
    · rw [Function.update_of_ne h2]
theorem hiEq_trans {r r' r'' : Regs w 990} (h : HiEq r r') (h' : HiEq r' r'') : HiEq r r'' :=
  fun i hi => (h i hi).trans (h' i hi)
theorem hiEq_ext (r : Regs w 990) (x : Regs w 960) : HiEq (ext r x) r := by
  intro i hi; simp only [ext]; rw [dif_neg (by omega)]
theorem hiEq_setCnt (r : Regs w 990) (x : ℕ) : HiEq (setCnt r x) r := by
  intro i hi
  unfold setCnt
  have h1 : i ≠ iHi := by intro e; subst e; simp [iHi] at hi
  have h2 : i ≠ iLo := by intro e; subst e; simp [iLo] at hi
  rw [Function.update_of_ne h1, Function.update_of_ne h2]
theorem setCnt_ext_congr {r r' : Regs w 990} (h : HiEq r r') (x : Regs w 960) (y : ℕ) :
    setCnt (ext r x) y = setCnt (ext r' x) y := by
  funext i
  unfold setCnt
  by_cases h1 : i = iHi
  · subst h1; simp only [Function.update_self]
  · rw [Function.update_of_ne h1, Function.update_of_ne h1]
    by_cases h2 : i = iLo
    · subst h2; simp only [Function.update_self]
    · rw [Function.update_of_ne h2, Function.update_of_ne h2]
      simp only [ext]
      split_ifs with h3
      · rfl
      · apply h
        have : i.val ≠ 963 := fun e => h2 (Fin.ext e)
        have : i.val ≠ 964 := fun e => h1 (Fin.ext e)
        omega
theorem cnt_ext (r : Regs w 990) (x : Regs w 960) : cnt (ext r x) = cnt r := by
  unfold cnt; simp only [ext, iHi, iLo]; rfl
theorem rd_setCnt (r : Regs w 990) (y : ℕ) : rd h960 (setCnt r y) = rd h960 r := by
  funext i
  simp only [rd, setCnt]
  have hi := i.isLt
  rw [Function.update_of_ne, Function.update_of_ne]
  · intro e; have := congrArg Fin.val e; simp [iLo] at this; omega
  · intro e; have := congrArg Fin.val e; simp [iHi] at this; omega
theorem view_update (b Sp a : ℕ) (ha : a < Sp) (mem : Mem w) (v : Word w) :
    view b Sp (Function.update mem (b + a) v) = Function.update (view b Sp mem) a v := by
  funext c
  by_cases hc : c = a
  · subst hc; simp [view, ha]
  · rw [Function.update_of_ne hc]
    simp only [view]
    split_ifs
    · rw [Function.update_of_ne (by omega)]
    · rfl
theorem merge_update (b Sp a : ℕ) (ha : a < Sp) (mem mi : Mem w) (v : Word w) :
    merge b Sp (Function.update mem (b + a) v) mi = merge b Sp mem mi := by
  funext x
  simp only [merge]
  split_ifs with h
  · rfl
  · rw [Function.update_of_ne (by omega)]
theorem merge_view (b Sp : ℕ) (mem : Mem w) : merge b Sp mem (view b Sp mem) = mem := by
  funext x
  simp only [merge, view]
  split_ifs with h1 h2
  · congr 1; omega
  · omega
  · rfl
theorem view_merge (b Sp : ℕ) (mem mi : Mem w) (hz : ∀ a, Sp ≤ a → mi a = Word.zero w) :
    view b Sp (merge b Sp mem mi) = mi := by
  funext a
  simp only [view, merge]
  split_ifs with h1 h2
  · congr 1; omega
  · omega
  · rw [hz a (by omega)]
theorem view_merge_disj (b Sp b' Sp' : ℕ) (hd : b + Sp ≤ b' ∨ b' + Sp' ≤ b) (mem mi : Mem w) :
    view b Sp (merge b' Sp' mem mi) = view b Sp mem := by
  funext a
  simp only [view, merge]
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl
theorem view_zero_hi (b Sp : ℕ) (mem : Mem w) (a : ℕ) (ha : Sp ≤ a) :
    view b Sp mem a = Word.zero w := by
  simp only [view]; rw [if_neg (by omega)]
theorem run_frame {K : ℕ} (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (m : Mem w) (r' : Regs w K) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ (M.run O f r m).support →
      ∀ a, (∀ e ∈ t, e.1 = true → e.2 ≠ a) → m' a = m a := by
  intro f
  induction f with
  | zero => intro r m r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r m r' m' t h a ha
    cases hs : M.step r with
    | halt =>
      rw [run_succ_halt M O f r m hs] at h
      simp at h; obtain ⟨-, rfl, -⟩ := h; rfl
    | read b nx =>
      rw [run_succ_read M O f r m hs] at h
      simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      rcases x with _ | ⟨r1, m1, t1⟩
      · simp at hx'
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        obtain ⟨rfl, rfl, rfl⟩ := hx'
        exact ih _ _ _ _ _ hx a (fun e he => ha e (List.mem_cons_of_mem _ he))
    | write b v nx =>
      rw [run_succ_write M O f r m hs] at h
      simp only [PMF.support_map, Set.mem_image] at h
      obtain ⟨x, hx, hx'⟩ := h
      rcases x with _ | ⟨r1, m1, t1⟩
      · simp at hx'
      · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
        obtain ⟨rfl, rfl, rfl⟩ := hx'
        rw [ih _ _ _ _ _ hx a (fun e he => ha e (List.mem_cons_of_mem _ he))]
        have hb : b ≠ a := ha (true, b) (by simp) rfl
        rw [Function.update_of_ne (Ne.symm hb)]
    | sample k hk nx =>
      rw [run_succ_sample M O f r m hs] at h
      simp only [PMF.mem_support_bind_iff] at h
      obtain ⟨i, -, hi⟩ := h
      exact ih _ _ _ _ _ hi a ha
    | query x nx =>
      rw [run_succ_query M O f r m hs] at h
      exact ih _ _ _ _ _ h a ha
theorem run_det {K : ℕ} {M : Machine w K} {O : Oracle w} {r : Regs w K} {m : Mem w}
    {r' : Regs w K} {m' : Mem w} {t : Trace} {k : ℕ} (h : DetExec M O r m r' m' t k) :
    ∀ F, M.run O (k + F) r m = (M.run O F r' m').map (Machine.appendOut t) := by
  induction h with
  | refl r m =>
    intro F
    rw [Nat.zero_add]
    conv_lhs => rw [← PMF.map_id (M.run O F r m)]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  | read hs _ ih =>
    intro F
    rw [Nat.add_right_comm, run_succ_read M O _ _ _ hs, ih, PMF.map_comp]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  | write hs _ ih =>
    intro F
    rw [Nat.add_right_comm, run_succ_write M O _ _ _ hs, ih, PMF.map_comp]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  | skip hs _ ih =>
    intro F
    rw [Nat.add_right_comm, run_succ_skip M O _ _ _ hs, ih]
  | query hs _ ih =>
    intro F
    rw [Nat.add_right_comm, run_succ_query M O _ _ _ hs, ih]
theorem appendOut_nil {K : ℕ} : Machine.appendOut (w := w) (K := K) [] = id := by
  funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
theorem callM_step (P : Regs w 990 → Option (CallS w)) (ctl : Regs w 990 → Op w 990)
    (r : Regs w 990) (c : CallS w) (h : P r = some c) : (callM P ctl).step r = callOp c r := by
  simp [callM, h]
theorem callM_step_ctl (P : Regs w 990 → Option (CallS w)) (ctl : Regs w 990 → Op w 990)
    (r : Regs w 990) (h : P r = none) : (callM P ctl).step r = ctl r := by
  simp [callM, h]
def post (c : CallS w) (r : Regs w 990) (ri : Regs w 960) (k : ℕ) : Regs w 990 :=
  c.ret (setCnt (ext r ri) (cnt r + k))
noncomputable def contF (N : Machine w 990) (O : Oracle w) (f2 : ℕ) (c : CallS w)
    (r : Regs w 990) (mem : Mem w) :
    Option (Regs w 960 × Mem w × Trace) → PMF (Option (Regs w 990 × Mem w × Trace))
  | none => PMF.pure none
  | some (ri, mi, ti) =>
    (N.run O f2 (post c r ri ti.length) (merge c.base c.Sp mem mi)).map
      (Machine.appendOut (relT c.base ti))
def CallOK (N : Machine w 990) (O : Oracle w) (f2 : ℕ) (c : CallS w) (r : Regs w 990)
    (mem : Mem w) (p : PMF (Option (Regs w 960 × Mem w × Trace))) : Prop :=
  none ∉ p.support ∧ ∀ ri mi ti, some (ri, mi, ti) ∈ p.support →
    (∀ e ∈ ti, e.2 < c.Sp) ∧ cnt r + ti.length ≤ c.C ∧
    none ∉ (N.run O f2 (post c r ri ti.length) (merge c.base c.Sp mem mi)).support
section run
variable (P : Regs w 990 → Option (CallS w)) (ctl : Regs w 990 → Op w 990) (O : Oracle w)
theorem exists_some_of_none_not_mem {α : Type*} (p : PMF (Option α)) (h : none ∉ p.support) :
    ∃ x, some x ∈ p.support := by
  obtain ⟨y, hy⟩ := p.support_nonempty
  rcases y with _ | x
  · exact absurd hy h
  · exact ⟨x, hy⟩
theorem run_call (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w) (f2 : ℕ) :
    ∀ (f : ℕ) (r : Regs w 990) (mem : Mem w), P r = some c →
      CallOK (callM P ctl) O f2 c r mem (c.M.run O f (rd h960 r) (view c.base c.Sp mem)) →
      (callM P ctl).run O (f + 1 + f2) r mem =
        (c.M.run O f (rd h960 r) (view c.base c.Sp mem)).bind
          (contF (callM P ctl) O f2 c r mem) := by
  intro f
  induction f with
  | zero => intro r mem _ h; exact absurd (by simp [Machine.run]) h.1
  | succ f ih =>
    intro r mem hr hok
    have hst := callM_step P ctl r c hr
    cases hs : c.M.step (rd h960 r) with
    | halt =>
      have hop : callOp c r = .sample 1 Nat.one_pos (fun _ => c.ret r) := by
        simp only [callOp, hs]
      rw [run_succ_halt c.M O f _ _ hs] at hok ⊢
      rw [PMF.pure_bind]
      have hp := hok.2 (rd h960 r) (view c.base c.Sp mem) [] (by simp)
      simp only [List.length_nil, Nat.add_zero, post, ext_rd, setCnt_cnt,
        merge_view] at hp
      rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega,
        run_succ_skip _ O _ r mem (hst.trans hop)]
      simp only [contF, List.length_nil, post, Nat.add_zero, ext_rd, setCnt_cnt, merge_view, relT,
        List.map_nil, appendOut_nil, PMF.map_id]
      exact run_mono _ O f2 _ _ hp.2.2 _ (by omega)
    | read a nx =>
      rw [run_succ_read c.M O f _ _ hs] at hok ⊢
      obtain ⟨x0, hx0⟩ := exists_some_of_none_not_mem _ hok.1
      have hx0' := hx0
      simp only [PMF.support_map, Set.mem_image] at hx0'
      obtain ⟨y, hy, hy'⟩ := hx0'
      rcases y with _ | ⟨ry, my, ty⟩
      · simp at hy'
      simp only [Option.map_some, Option.some.injEq] at hy'
      subst hy'
      have hg := hok.2 _ _ _ hx0
      have ha : a < c.Sp := hg.1 (false, a) (by simp)
      have hcn : cnt r < c.C := by have := hg.2.1; simp at this; omega
      have hop : callOp c r =
          .read (c.base + a) (fun v => setCnt (ext r (nx v)) (cnt r + 1)) := by
        simp only [callOp, hs, if_pos (And.intro ha hcn)]
      obtain ⟨r1, hr1⟩ : ∃ r1, r1 = setCnt (ext r (nx (mem (c.base + a)))) (cnt r + 1) := ⟨_, rfl⟩
      have hva : view c.base c.Sp mem a = mem (c.base + a) := by simp [view, ha]
      have hrd : rd h960 r1 = nx (mem (c.base + a)) := by rw [hr1, rd_setCnt, rd_ext]
      have hhi : HiEq r1 r := by rw [hr1]; exact hiEq_trans (hiEq_setCnt _ _) (hiEq_ext _ _)
      have hc1 : cnt r1 = cnt r + 1 := by rw [hr1]; exact cnt_setCnt _ _ (by omega)
      have hpost : ∀ ri k, post c r1 ri k = post c r ri (k + 1) := by
        intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, hc1]; congr 2; omega
      have hP1 : P r1 = some c := (hP _ _ hhi).trans hr
      rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega,
        run_succ_read _ O _ r mem (hst.trans hop), ← hr1]
      have hok1 : CallOK (callM P ctl) O f2 c r1 mem
          (c.M.run O f (rd h960 r1) (view c.base c.Sp mem)) := by
        rw [hrd, ← hva]
        refine ⟨fun hn => hok.1 ?_, fun ri mi ti hx => ?_⟩
        · simp only [PMF.support_map, Set.mem_image]; exact ⟨none, hn, rfl⟩
        · have := hok.2 ri mi ((false, a) :: ti) (by
            simp only [PMF.support_map, Set.mem_image]; exact ⟨_, hx, rfl⟩)
          refine ⟨fun e he => this.1 e (List.mem_cons_of_mem _ he), ?_, ?_⟩
          · rw [hc1]; have := this.2.1; simp at this; omega
          · rw [hpost]; simpa using this.2.2
      rw [ih r1 mem hP1 hok1, hrd, ← hva, PMF.map_bind, PMF.bind_map]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · simp [contF, PMF.pure_map]
      · simp only [contF, Function.comp_apply, Option.map_some, PMF.map_comp, List.length_cons,
          hpost]
        congr 1; funext z; rcases z with _ | ⟨a', b', c'⟩ <;> simp [Machine.appendOut, relT]
    | write a v nx =>
      rw [run_succ_write c.M O f _ _ hs] at hok ⊢
      obtain ⟨x0, hx0⟩ := exists_some_of_none_not_mem _ hok.1
      have hx0' := hx0
      simp only [PMF.support_map, Set.mem_image] at hx0'
      obtain ⟨y, hy, hy'⟩ := hx0'
      rcases y with _ | ⟨ry, my, ty⟩
      · simp at hy'
      simp only [Option.map_some, Option.some.injEq] at hy'
      subst hy'
      have hg := hok.2 _ _ _ hx0
      have ha : a < c.Sp := hg.1 (true, a) (by simp)
      have hcn : cnt r < c.C := by have := hg.2.1; simp at this; omega
      have hop : callOp c r = .write (c.base + a) v (setCnt (ext r nx) (cnt r + 1)) := by
        simp only [callOp, hs, if_pos (And.intro ha hcn)]
      obtain ⟨r1, hr1⟩ : ∃ r1, r1 = setCnt (ext r nx) (cnt r + 1) := ⟨_, rfl⟩
      have hrd : rd h960 r1 = nx := by rw [hr1, rd_setCnt, rd_ext]
      have hhi : HiEq r1 r := by rw [hr1]; exact hiEq_trans (hiEq_setCnt _ _) (hiEq_ext _ _)
      have hc1 : cnt r1 = cnt r + 1 := by rw [hr1]; exact cnt_setCnt _ _ (by omega)
      have hpost : ∀ ri k, post c r1 ri k = post c r ri (k + 1) := by
        intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, hc1]; congr 2; omega
      have hP1 : P r1 = some c := (hP _ _ hhi).trans hr
      obtain ⟨mem1, hm1⟩ : ∃ m1, m1 = Function.update mem (c.base + a) v := ⟨_, rfl⟩
      have hvw : view c.base c.Sp mem1 = Function.update (view c.base c.Sp mem) a v :=
        by rw [hm1]; exact view_update _ _ _ ha _ _
      have hmg : ∀ mi, merge c.base c.Sp mem1 mi = merge c.base c.Sp mem mi :=
        fun mi => by rw [hm1]; exact merge_update _ _ _ ha _ _ _
      rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega,
        run_succ_write _ O _ r mem (hst.trans hop), ← hr1, ← hm1]
      have hok1 : CallOK (callM P ctl) O f2 c r1 mem1
          (c.M.run O f (rd h960 r1) (view c.base c.Sp mem1)) := by
        rw [hrd, hvw]
        refine ⟨fun hn => hok.1 ?_, fun ri mi ti hx => ?_⟩
        · simp only [PMF.support_map, Set.mem_image]; exact ⟨none, hn, rfl⟩
        · have := hok.2 ri mi ((true, a) :: ti) (by
            simp only [PMF.support_map, Set.mem_image]; exact ⟨_, hx, rfl⟩)
          refine ⟨fun e he => this.1 e (List.mem_cons_of_mem _ he), ?_, ?_⟩
          · rw [hc1]; have := this.2.1; simp at this; omega
          · rw [hpost, hmg]; simpa using this.2.2
      rw [ih r1 mem1 hP1 hok1, hrd, hvw, PMF.map_bind, PMF.bind_map]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · simp [contF, PMF.pure_map]
      · simp only [contF, Function.comp_apply, Option.map_some, PMF.map_comp, List.length_cons,
          hpost, hmg]
        congr 1; funext z; rcases z with _ | ⟨a', b', c'⟩ <;> simp [Machine.appendOut, relT]
    | sample k hk nx =>
      have hop : callOp c r = .sample k hk (fun i => ext r (nx i)) := by simp only [callOp, hs]
      rw [run_succ_sample c.M O f _ _ hs] at hok ⊢
      rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega,
        run_succ_sample _ O _ r mem (hst.trans hop), PMF.bind_bind]
      congr 1; funext i
      have hhi : HiEq (ext r (nx i)) r := hiEq_ext _ _
      have hpost : ∀ ri k, post c (ext r (nx i)) ri k = post c r ri k := by
        intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, cnt_ext]
      have hok1 : CallOK (callM P ctl) O f2 c (ext r (nx i)) mem
          (c.M.run O f (rd h960 (ext r (nx i))) (view c.base c.Sp mem)) := by
        rw [rd_ext]
        refine ⟨fun hn => hok.1 ?_, fun ri mi ti hx => ?_⟩
        · simp only [PMF.mem_support_bind_iff]; exact ⟨i, by simp, hn⟩
        · have := hok.2 ri mi ti (by simp only [PMF.mem_support_bind_iff]; exact ⟨i, by simp, hx⟩)
          refine ⟨this.1, by rw [cnt_ext]; exact this.2.1, ?_⟩
          rw [hpost]; exact this.2.2
      rw [ih _ mem ((hP _ _ hhi).trans hr) hok1, rd_ext]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · rfl
      · simp only [contF, hpost]
    | query x nx =>
      have hop : callOp c r = .query x (fun v => ext r (nx v)) := by simp only [callOp, hs]
      rw [run_succ_query c.M O f _ _ hs] at hok ⊢
      rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega,
        run_succ_query _ O _ r mem (hst.trans hop)]
      have hhi : HiEq (ext r (nx (O x))) r := hiEq_ext _ _
      have hpost : ∀ ri k, post c (ext r (nx (O x))) ri k = post c r ri k := by
        intro ri k; simp only [post]; rw [setCnt_ext_congr hhi, cnt_ext]
      have hok1 : CallOK (callM P ctl) O f2 c (ext r (nx (O x))) mem
          (c.M.run O f (rd h960 (ext r (nx (O x)))) (view c.base c.Sp mem)) := by
        rw [rd_ext]
        refine ⟨hok.1, fun ri mi ti hx => ?_⟩
        have := hok.2 ri mi ti hx
        refine ⟨this.1, by rw [cnt_ext]; exact this.2.1, ?_⟩
        rw [hpost]; exact this.2.2
      rw [ih _ mem ((hP _ _ hhi).trans hr) hok1, rd_ext]
      congr 1; funext y
      rcases y with _ | ⟨ri, mi, ti⟩
      · rfl
      · simp only [contF, hpost]
theorem run_call_pure (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w) (f f2 : ℕ)
    (r : Regs w 990) (mem : Mem w) (hr : P r = some c) (ri : Regs w 960) (mi : Mem w) (ti : Trace)
    (he : c.M.run O f (rd h960 r) (view c.base c.Sp mem) = PMF.pure (some (ri, mi, ti)))
    (ha : ∀ e ∈ ti, e.2 < c.Sp) (hb : cnt r + ti.length ≤ c.C)
    (hn : none ∉ ((callM P ctl).run O f2 (post c r ri ti.length) (merge c.base c.Sp mem mi)).support) :
    (callM P ctl).run O (f + 1 + f2) r mem =
      ((callM P ctl).run O f2 (post c r ri ti.length) (merge c.base c.Sp mem mi)).map
        (Machine.appendOut (relT c.base ti)) := by
  rw [run_call P ctl O hP c hC f2 f r mem hr (by
    rw [he]; refine ⟨by simp, fun ri' mi' ti' h => ?_⟩
    simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨ha, hb, hn⟩), he, PMF.pure_bind]
  rfl
theorem run_call_map {α : Type*} (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w)
    (f f2 : ℕ) (r : Regs w 990) (mem : Mem w) (hr : P r = some c) (μ : PMF α)
    (g : α → Regs w 960 × Mem w × Trace)
    (he : c.M.run O f (rd h960 r) (view c.base c.Sp mem) = μ.map (fun x => some (g x)))
    (hg : ∀ x ∈ μ.support, (∀ e ∈ (g x).2.2, e.2 < c.Sp) ∧ cnt r + (g x).2.2.length ≤ c.C ∧
      none ∉ ((callM P ctl).run O f2 (post c r (g x).1 (g x).2.2.length)
        (merge c.base c.Sp mem (g x).2.1)).support) :
    (callM P ctl).run O (f + 1 + f2) r mem =
      μ.bind fun x => ((callM P ctl).run O f2 (post c r (g x).1 (g x).2.2.length)
        (merge c.base c.Sp mem (g x).2.1)).map (Machine.appendOut (relT c.base (g x).2.2)) := by
  rw [run_call P ctl O hP c hC f2 f r mem hr (by
    rw [he]; refine ⟨by simp, fun ri' mi' ti' h => ?_⟩
    simp only [PMF.support_map, Set.mem_image, Option.some.injEq] at h
    obtain ⟨x, hx, hxe⟩ := h
    have := hg x hx; rw [hxe] at this; exact this), he, PMF.bind_map]
  rfl
end run
theorem view_merge_run {K : ℕ} (M : Machine w K) (O : Oracle w) (f : ℕ) (b Sp : ℕ) (mem : Mem w)
    (r : Regs w K) (r' : Regs w K) (mi : Mem w) (t : Trace)
    (h : some (r', mi, t) ∈ (M.run O f r (view b Sp mem)).support) (ht : ∀ e ∈ t, e.2 < Sp) :
    view b Sp (merge b Sp mem mi) = mi := by
  apply view_merge
  intro a ha
  rw [run_frame M O f r _ r' mi t h a (fun e he _ => by have := ht e he; omega)]
  exact view_zero_hi b Sp mem a ha
end CombX.Call
end
section
set_option autoImplicit false
namespace CombX.Ctl
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call
variable {w : ℕ}
section det
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem det_skip (r : Regs w 990) (mem : Mem w) (nx : Fin 1 → Regs w 990)
    (hP : P r = none) (hc : ctl0 r = .sample 1 Nat.one_pos nx) :
    DetExec (gM P D Cm Sm ctl0) O r mem (fixS D (nx 0) (cnt r)) mem [] 1 := by
  have hst : (gM P D Cm Sm ctl0).step r = .sample 1 Nat.one_pos (fun i => fixS D (nx i) (cnt r)) := by
    simp only [gM]; rw [callM_step_ctl _ _ _ hP, hc]; rfl
  exact DetExec.skip hst (DetExec.refl _ _)
end det
theorem setCnt_setCnt (r : Regs w 990) (k k' : ℕ) : setCnt (setCnt r k) k' = setCnt r k' := by
  funext i
  unfold setCnt
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; simp_all)
theorem setCnt_lo (r : Regs w 990) (k : ℕ) (i : Fin (990 + 3)) (hi : i.val < 963 ∨ 965 ≤ i.val) :
    setCnt r k i = r i := by
  unfold setCnt
  have h1 : i ≠ iLo := by intro e; subst e; simp [iLo] at hi
  have h2 : i ≠ iHi := by intro e; subst e; simp [iHi] at hi
  rw [Function.update_of_ne h2, Function.update_of_ne h1]
end CombX.Ctl
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma uprob_eq_zero {Ω : Type*} [Fintype Ω] {E : Ω → Prop} (h : ∀ ω, ¬ E ω) :
    uprob E = 0 := by
  classical
  unfold uprob
  rw [Finset.filter_false_of_mem (fun ω _ => h ω)]
  simp
end OptBinsSol
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma uprob_mono {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    uprob E ≤ uprob F := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢; exact h ω hω
end OptBinsSol
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma uprob_exists_le {Ω ι : Type*} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ j, E j ω) ≤ ∑ j, uprob (E j) := by
  classical
  unfold uprob
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h : (univ.filter fun ω => ∃ j, E j ω) ⊆ univ.biUnion fun j => univ.filter (E j) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
    exact hω
  have key : (univ.filter fun ω => ∃ j, E j ω).card ≤ ∑ j, (univ.filter (E j)).card :=
    (Finset.card_le_card h).trans Finset.card_biUnion_le
  have key' : ((univ.filter fun ω => ∃ j, E j ω).card : ℝ) ≤
      ∑ j, ((univ.filter (E j)).card : ℝ) := by exact_mod_cast key
  convert key' using 3
  all_goals first | rfl | (ext ω; simp)
end OptBinsSol
end
section
namespace OptBinsSol
open Finset OptBins OblivCircuit
lemma validCuckoo_of_hall {n m s : ℕ} (u v : Fin n → Fin m)
    (h : ∀ S : Finset (Fin n), S.card ≤ (S.image u ∪ S.image v).card + s) :
    ValidCuckoo u v s := by
  classical
  let t : Fin n → Finset (Fin m ⊕ Fin s) := fun i =>
    insert (Sum.inl (u i)) (insert (Sum.inl (v i)) (univ.map Function.Embedding.inr))
  have hall : ∀ S : Finset (Fin n), S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with hS | ⟨i0, hi0⟩
    · subst hS; simp
    have hsub : ((S.image u ∪ S.image v).map Function.Embedding.inl) ∪
        (univ.map Function.Embedding.inr) ⊆ S.biUnion t := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx
        rcases Finset.mem_union.mp hb with hb | hb
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [t]⟩
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
          exact Finset.mem_biUnion.mpr ⟨i, hi, by simp [t]⟩
      · obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_biUnion.mpr ⟨i0, hi0, by simp [t]⟩
    have hdisj : Disjoint ((S.image u ∪ S.image v).map Function.Embedding.inl)
        (univ.map Function.Embedding.inr : Finset (Fin m ⊕ Fin s)) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_map, Function.Embedding.inl_apply, Function.Embedding.inr_apply,
        mem_univ, true_and] at hx hx'
      obtain ⟨b, -, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hx'
      cases hc
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, card_map, card_map, card_univ,
      Fintype.card_fin] at this
    exact (h S).trans this
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  refine ⟨fun i => (f i).getLeft?, ?_, ?_, ?_⟩
  · intro i
    show (f i).getLeft? = none ∨ (f i).getLeft? = some (u i) ∨ (f i).getLeft? = some (v i)
    have := hft i
    simp only [t, mem_insert, mem_map, mem_univ, true_and, Function.Embedding.inr_apply] at this
    rcases this with h1 | h1 | ⟨c, h1⟩
    · right; left; rw [h1]; rfl
    · right; right; rw [h1]; rfl
    · left; rw [← h1]; rfl
  · intro i j hi hij
    simp only at hi hij
    apply hfinj
    cases hfi : f i with
    | inl b =>
      cases hfj : f j with
      | inl b' =>
        rw [hfi, hfj] at hij
        simp only [Sum.getLeft?_inl, Option.some.injEq] at hij
        rw [hij]
      | inr c =>
        rw [hfi, hfj] at hij
        simp at hij
    | inr c =>
      rw [hfi] at hi
      simp at hi
  · have hsub : (univ.filter fun i => (f i).getLeft? = none).image f ⊆
        univ.map Function.Embedding.inr := by
      intro x hx
      simp only [mem_image, mem_filter, mem_univ, true_and] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [mem_map, mem_univ, true_and, Function.Embedding.inr_apply]
      cases hfi : f i with
      | inl b => rw [hfi] at hi; simp at hi
      | inr c => exact ⟨c, rfl⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hfinj, card_map, card_univ, Fintype.card_fin] at this
    convert this using 2
lemma exists_box_of_not_valid {n m s : ℕ} (u v : Fin n → Fin m) (h : ¬ ValidCuckoo u v s) :
    ∃ k ∈ Icc 1 n, ∃ K ∈ powersetCard k (univ : Finset (Fin m)),
      ∃ T ∈ powersetCard (k + s + 1) (univ : Finset (Fin n)), ∀ i ∈ T, u i ∈ K ∧ v i ∈ K := by
  classical
  have : ¬ ∀ S : Finset (Fin n), S.card ≤ (S.image u ∪ S.image v).card + s :=
    fun hh => h (validCuckoo_of_hall u v hh)
  push Not at this
  obtain ⟨S, hS⟩ := this
  set K := S.image u ∪ S.image v with hKdef
  have hSne : S.Nonempty := by rw [← Finset.card_pos]; omega
  obtain ⟨i0, hi0⟩ := hSne
  have hK1 : 1 ≤ K.card :=
    Finset.card_pos.mpr ⟨u i0, mem_union_left _ (mem_image_of_mem u hi0)⟩
  have hSn : S.card ≤ n := by have := card_le_univ S; simpa using this
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (n := K.card + s + 1) (by omega)
  refine ⟨K.card, mem_Icc.mpr ⟨hK1, by omega⟩, K, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, T,
    mem_powersetCard.mpr ⟨subset_univ _, hT⟩, fun i hi => ⟨?_, ?_⟩⟩
  · exact mem_union_left _ (mem_image_of_mem u (hTS hi))
  · exact mem_union_right _ (mem_image_of_mem v (hTS hi))
lemma uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob; congr
lemma uprob_bex_le {Ω ι : Type*} [Fintype Ω] (I : Finset ι) (E : ι → Ω → Prop) :
    uprob (fun ω => ∃ x ∈ I, E x ω) ≤ ∑ x ∈ I, uprob (E x) := by
  rw [← Finset.sum_coe_sort I]
  refine le_trans (uprob_mono fun ω h => ?_) (uprob_exists_le (fun (x : I) => E x.1))
  obtain ⟨x, hx, h⟩ := h
  exact ⟨⟨x, hx⟩, h⟩
lemma box_count {n m : ℕ} (hm : 0 < m) (T : Finset (Fin n)) (K : Finset (Fin m)) :
    ((univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K).card : ℝ) / (m : ℝ) ^ n
      = ((K.card : ℝ) / m) ^ T.card := by
  classical
  have h1 : (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) =
      Fintype.piFinset (fun i => if i ∈ T then K else univ) := by
    ext f
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hf i
      split_ifs with hi
      · exact hf i hi
      · exact mem_univ _
    · intro hf i hi
      have := hf i
      rwa [if_pos hi] at this
  rw [h1, Fintype.card_piFinset]
  push_cast
  rw [← Fin.prod_const n (m : ℝ), ← Finset.prod_div_distrib]
  have h2 : ∀ i : Fin n, ((if i ∈ T then K else univ).card : ℝ) / m =
      if i ∈ T then (K.card : ℝ) / m else 1 := by
    intro i
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    split_ifs
    · rfl
    · rw [card_univ, Fintype.card_fin, div_self hm']
  simp_rw [h2]
  rw [Finset.prod_ite_mem, Finset.prod_const, Finset.univ_inter]
lemma box_prob {n m : ℕ} (hm : 0 < m) (T : Finset (Fin n)) (K : Finset (Fin m)) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K)
      = ((K.card : ℝ) / m) ^ (2 * T.card) := by
  classical
  rw [uprob_eq]
  have hP : (univ.filter fun uv : (Fin n → Fin m) × (Fin n → Fin m) =>
        ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K) =
      (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) ×ˢ
        (univ.filter fun f : Fin n → Fin m => ∀ i ∈ T, f i ∈ K) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · intro h; exact ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩
    · rintro ⟨h1, h2⟩ i hi; exact ⟨h1 i hi, h2 i hi⟩
  rw [hP, card_product, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [mul_comm 2, pow_mul, ← box_count hm T K]
  ring
lemma q_le : Real.exp (5 / 2) / 16 ≤ 4 / 5 := by
  have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h5 : Real.exp (5 / 2) ^ 2 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hpos := Real.exp_pos (5 / 2)
  have he0 := Real.exp_pos 1
  have : Real.exp 1 ^ 5 < 2.7182818286 ^ 5 := by gcongr
  nlinarith
lemma term_bound {n m s k : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) :
    (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ ((s + 1).factorial : ℝ) * 2 ^ (s + 1) / ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1))
          * (Real.exp (5 / 2) / 16) ^ k := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 16 * (n : ℝ) ≤ m := by exact_mod_cast hm
  have hMpos : (0 : ℝ) < m := by linarith
  have hK0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hA : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k m
  have hB : (n.choose (k + s + 1) : ℝ) ≤ (n : ℝ) ^ (k + s + 1) / (k + s + 1).factorial :=
    Nat.choose_le_pow_div (k + s + 1) n
  have e1 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) hK0 k
  have e2 : (k : ℝ) ^ (k + s + 1) / (k + s + 1).factorial ≤ Real.exp k :=
    Real.pow_div_factorial_le_exp (k : ℝ) hK0 _
  have e3 : (k : ℝ) ^ (s + 1) ≤ (s + 1).factorial * 2 ^ (s + 1) * Real.exp ((k : ℝ) / 2) := by
    have := Real.pow_div_factorial_le_exp ((k : ℝ) / 2) (by positivity) (s + 1)
    rw [div_pow, div_div, div_le_iff₀ (by positivity)] at this
    linarith
  have hMpow : ((16 : ℝ) * n) ^ (k + 2 * (s + 1)) ≤ (m : ℝ) ^ (k + 2 * (s + 1)) :=
    pow_le_pow_left₀ (by positivity) hM _
  have hcm : (0 : ℝ) ≤ m.choose k := Nat.cast_nonneg _
  have hcn : (0 : ℝ) ≤ n.choose (k + s + 1) := Nat.cast_nonneg _
  calc (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ ((m : ℝ) ^ k / k.factorial) * ((n : ℝ) ^ (k + s + 1) / (k + s + 1).factorial)
          * ((k : ℝ) / m) ^ (2 * (k + s + 1)) := by gcongr
    _ = ((k : ℝ) ^ k / k.factorial) * ((k : ℝ) ^ (k + s + 1) / (k + s + 1).factorial)
          * (k : ℝ) ^ (s + 1) * ((n : ℝ) ^ (k + s + 1) / (m : ℝ) ^ (k + 2 * (s + 1))) := by
        rw [div_pow, show 2 * (k + s + 1) = k + (k + s + 1) + (s + 1) by ring]
        have : (m : ℝ) ^ (k + (k + s + 1) + (s + 1)) = (m : ℝ) ^ k * (m : ℝ) ^ (k + 2 * (s + 1)) := by
          rw [← pow_add]; congr 1; ring
        rw [this]
        field_simp
        ring
    _ ≤ Real.exp k * Real.exp k * ((s + 1).factorial * 2 ^ (s + 1) * Real.exp ((k : ℝ) / 2))
          * ((n : ℝ) ^ (k + s + 1) / ((16 : ℝ) * n) ^ (k + 2 * (s + 1))) := by
        gcongr
    _ = ((s + 1).factorial : ℝ) * 2 ^ (s + 1) / ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1))
          * (Real.exp (5 / 2) / 16) ^ k := by
        have hexp : Real.exp k * Real.exp k * Real.exp ((k : ℝ) / 2) = Real.exp (5 / 2) ^ k := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]; congr 1; ring
        rw [div_pow, show (k + s + 1) = k + (s + 1) by ring]
        field_simp
        rw [← hexp]
        ring
lemma sum_bound {n m s : ℕ} (hn : 0 < n) (hm : 16 * n ≤ m) :
    ∑ k ∈ Icc 1 n, (m.choose k : ℝ) * (n.choose (k + s + 1)) * ((k : ℝ) / m) ^ (2 * (k + s + 1))
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  set C := ((s + 1).factorial : ℝ) * 2 ^ (s + 1) /
    ((16 : ℝ) ^ (s + 1) * 16 ^ (s + 1) * (n : ℝ) ^ (s + 1)) with hC
  set q := Real.exp (5 / 2) / 16 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 4 / 5 := q_le
  have hC0 : 0 ≤ C := by positivity
  calc _ ≤ ∑ k ∈ Icc 1 n, C * q ^ k := Finset.sum_le_sum fun k _ => term_bound hn hm
    _ = C * ∑ k ∈ Ico 1 (n + 1), q ^ k := by rw [← Finset.mul_sum]; rfl
    _ ≤ C * (q ^ 1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 (by linarith)) hC0
    _ ≤ C * 4 := by
        apply mul_le_mul_of_nonneg_left _ hC0
        rw [pow_one, div_le_iff₀ (by linarith)]
        linarith
    _ ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
        rw [hC, mul_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h64 : (2 : ℝ) ^ (s + 1) * 32 ^ (s + 1) ≤ 16 ^ (s + 1) * 16 ^ (s + 1) := by
          rw [← mul_pow, ← mul_pow]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hf : (0 : ℝ) ≤ (s + 1).factorial := Nat.cast_nonneg _
        have hn' : (0 : ℝ) ≤ (n : ℝ) ^ (s + 1) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h64 (mul_nonneg hf hn')]
theorem cuckoo_real (n m s : ℕ) (hn : 0 < n) (hm : 16 * n ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  have hm0 : 0 < m := by omega
  refine le_trans ?_ (sum_bound (s := s) hn hm)
  refine le_trans (uprob_mono fun uv h => exists_box_of_not_valid uv.1 uv.2 h) ?_
  refine le_trans (uprob_bex_le _ _) (Finset.sum_le_sum fun k _ => ?_)
  refine le_trans (uprob_bex_le _ _) ?_
  have : ∀ K ∈ powersetCard k (univ : Finset (Fin m)),
      uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) =>
        ∃ T ∈ powersetCard (k + s + 1) (univ : Finset (Fin n)), ∀ i ∈ T, uv.1 i ∈ K ∧ uv.2 i ∈ K)
      ≤ (n.choose (k + s + 1) : ℝ) * ((k : ℝ) / m) ^ (2 * (k + s + 1)) := by
    intro K hK
    rw [mem_powersetCard] at hK
    refine le_trans (uprob_bex_le _ _) ?_
    rw [Finset.sum_congr rfl fun T hT => box_prob hm0 T K]
    rw [Finset.sum_congr rfl fun T hT => by rw [(mem_powersetCard.mp hT).2, hK.2]]
    rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine le_trans (Finset.sum_le_sum this) ?_
  rw [Finset.sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
end OptBinsSol
end
section
namespace OblivRAMLib
open OblivRAM OptBins
open OblivCircuit (uprob)
theorem uprob_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : β → Prop) :
    uprob (fun a => P (e a)) = uprob P := by
  classical
  unfold uprob
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun a _ => e a) (by simp) (by simp)
    (fun b hb => ⟨e.symm b, by simpa using hb, by simp⟩)
theorem uprob_fst {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    uprob (fun x : α × β => P x.1) = uprob P := by
  classical
  unfold uprob
  have h1 : (Finset.univ.filter fun x : α × β => P x.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by ext x; simp
  rw [h1, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  have : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp
theorem uprob_snd {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] (P : β → Prop) :
    uprob (fun x : α × β => P x.2) = uprob P := by
  rw [← uprob_fst (β := α) P]
  exact uprob_equiv (Equiv.prodComm α β) (fun x : β × α => P x.1)
theorem uprob_mono {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a → Q a) :
    uprob P ≤ uprob Q := by
  classical
  unfold uprob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun a ha => by simp at ha ⊢; exact h a ha)
theorem uprob_nonneg {α : Type*} [Fintype α] (P : α → Prop) : 0 ≤ uprob P := by
  unfold uprob; positivity
theorem uniform_prob_eq {α : Type*} [Fintype α] [Nonempty α] (P : α → Prop) :
    ((PMF.uniformOfFintype α).toOuterMeasure {a | P a}).toReal = uprob P := by
  classical
  rw [PMF.toOuterMeasure_uniformOfFintype_apply]
  unfold uprob
  rw [ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast]
  congr 2
  rw [Fintype.card_subtype]
  rfl
theorem uprob_restrict {D X ι : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
    [Fintype ι] [DecidableEq ι] (p : ι → D) (hp : Function.Injective p) (P : (ι → X) → Prop) :
    uprob (fun O : D → X => P (fun i => O (p i))) = uprob P := by
  classical
  let q : D → Prop := fun d => d ∈ Finset.univ.image p
  let e : (D → X) ≃ ({d // q d} → X) × ({d // ¬ q d} → X) :=
    ((Equiv.sumCompl q).arrowCongr (Equiv.refl X)).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let g : ι ≃ {d // q d} := Equiv.ofBijective (fun i => ⟨p i, Finset.mem_image_of_mem p
      (Finset.mem_univ i)⟩) ⟨fun a b h => hp (congrArg Subtype.val h), fun ⟨d, hd⟩ => by
        obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hd
        exact ⟨i, Subtype.ext hi⟩⟩
  have key : ∀ O : D → X, (fun i => O (p i)) = fun i => (e O).1 (g i) := by
    intro O; funext i; rfl
  simp_rw [key]
  rw [uprob_equiv e (fun y => P (fun i => y.1 (g i)))]
  rw [uprob_fst (fun z : {d // q d} → X => P (fun i => z (g i)))]
  exact uprob_equiv ((g.symm).arrowCongr (Equiv.refl X)) P
theorem uprob_red {w j : ℕ} (hj : j ≤ w) {ι : Type*} [Fintype ι] [DecidableEq ι] (P : (ι → Fin (2 ^ j)) → Prop) :
    uprob (fun y : ι → Word w => P (fun i => red w j (y i))) = uprob P := by
  have hpow : 2 ^ (w - j) * 2 ^ j = 2 ^ w := by rw [← pow_add, Nat.sub_add_cancel hj]
  let c : Fin (2 ^ (w - j)) × Fin (2 ^ j) ≃ Word w := finProdFinEquiv.trans (finCongr hpow)
  have hc : ∀ x, red w j (c x) = x.2 := by
    rintro ⟨a, b⟩
    apply Fin.ext
    simp only [red, c, Equiv.trans_apply, finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt]
  let e : (ι → Fin (2 ^ (w - j))) × (ι → Fin (2 ^ j)) ≃ (ι → Word w) :=
    (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr (Equiv.refl ι) c)
  have he : ∀ z, (fun i => red w j (e z i)) = z.2 := by
    intro z; funext i; exact hc _
  rw [← uprob_equiv e]
  simp_rw [he]
  exact uprob_snd P
theorem validCuckoo_restrict {n k m s : ℕ} (u v : Fin (n + k) → Fin m)
    (h : ValidCuckoo u v s) :
    ValidCuckoo (fun i => u (Fin.castAdd k i)) (fun i => v (Fin.castAdd k i)) s := by
  classical
  obtain ⟨a, h1, h2, h3⟩ := h
  refine ⟨fun i => a (Fin.castAdd k i), fun i => h1 _, fun i j hi hij => ?_, ?_⟩
  · exact Fin.castAdd_injective _ _ (h2 _ _ hi hij)
  · refine le_trans ?_ h3
    refine Finset.card_le_card_of_injOn (Fin.castAdd k) (fun i hi => by simpa using hi) ?_
    intro i _ j _ hij; exact Fin.castAdd_injective _ _ hij
theorem cuckoo_fail_le (n k m s : ℕ) (hn : 0 < n + k) (hm : 16 * (n + k) ≤ m) :
    uprob (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * ((n + k : ℕ) : ℝ)) ^ (s + 1) := by
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨by omega⟩
  let e : (Fin (n + k) → Fin m) ≃ (Fin n → Fin m) × (Fin k → Fin m) :=
    (finSumFinEquiv.arrowCongr (Equiv.refl (Fin m))).symm.trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  let E2 : (Fin (n + k) → Fin m) × (Fin (n + k) → Fin m) ≃
      ((Fin n → Fin m) × (Fin n → Fin m)) × ((Fin k → Fin m) × (Fin k → Fin m)) :=
    (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)
  have hE : ∀ y, (E2 y).1 = ((fun i => y.1 (Fin.castAdd k i)), (fun i => y.2 (Fin.castAdd k i))) := by
    intro y; rfl
  rw [← uprob_fst (β := (Fin k → Fin m) × (Fin k → Fin m))
    (fun uv : (Fin n → Fin m) × (Fin n → Fin m) => ¬ ValidCuckoo uv.1 uv.2 s)]
  rw [← uprob_equiv E2]
  refine le_trans (uprob_mono (Q := fun y : (Fin (n + k) → Fin m) × (Fin (n + k) → Fin m) =>
    ¬ ValidCuckoo y.1 y.2 s) ?_) (OptBinsSol.cuckoo_real (n + k) m s hn hm)
  intro y hy hv
  rw [hE] at hy
  exact hy (validCuckoo_restrict _ _ hv)
theorem oracle_cuckoo_fail_le {w j n k s : ℕ} (hj : j ≤ w) (hn : 0 < n + k)
    (hm : 16 * (n + k) ≤ 2 ^ j) (p0 p1 : Fin n → (Fin 3 → Word w))
    (hp : Function.Injective (Sum.elim p0 p1)) :
    uprob (fun O : Oracle w => ¬ ValidCuckoo (fun i => red w j (O (p0 i)))
        (fun i => red w j (O (p1 i))) s)
      ≤ 4 * ((s + 1).factorial : ℝ) / (32 * ((n + k : ℕ) : ℝ)) ^ (s + 1) := by
  classical
  have h1 := uprob_restrict (X := Word w) (Sum.elim p0 p1) hp
    (fun y => ¬ ValidCuckoo (fun i => red w j (y (Sum.inl i))) (fun i => red w j (y (Sum.inr i))) s)
  simp only [Sum.elim_inl, Sum.elim_inr] at h1
  rw [h1]
  have h2 := uprob_red (ι := Fin n ⊕ Fin n) hj
    (fun y => ¬ ValidCuckoo (fun i => y (Sum.inl i)) (fun i => y (Sum.inr i)) s)
  simp only at h2
  rw [h2]
  rw [← uprob_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (Fin (2 ^ j))).symm] at *
  exact le_trans (le_of_eq (by rfl)) (cuckoo_fail_le n k (2 ^ j) s hn hm)
end OblivRAMLib
end
section
namespace OblivRAMLib
theorem uniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
    Finset.sum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a _ ha
    have : b ≠ e a := fun h => ha (by rw [h]; simp)
    simp [this]
  · simp
theorem uniform_prod {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    PMF.uniformOfFintype (α × β) =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).map (Prod.mk a) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp [Fintype.card_prod, ENNReal.mul_inv]
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  · intro a' _ ha
    rw [PMF.map_apply]
    simp [Ne.symm ha]
  · simp
variable {D X Hst : Type*} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X]
end OblivRAMLib
end
section
namespace OblivRAMLib.TwoChoice
open OblivRAM OblivHT OblivRAMLib.ScanHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
theorem hsh_uniform {j : ℕ} (hw : 1 ≤ w) (hj : j ≤ w) :
    (PMF.uniformOfFintype (Oracle w)).map (hsh j) =
      PMF.uniformOfFintype (Word w → Fin (2 ^ j) × Fin (2 ^ j)) := by
  classical
  apply close_zero_eq
  intro E
  rw [PMF.toOuterMeasure_map_apply]
  have h1 := uniform_prob_eq (α := Oracle w) (fun O => hsh j O ∈ E)
  have h2 := uniform_prob_eq (α := Word w → Fin (2 ^ j) × Fin (2 ^ j)) (fun F => F ∈ E)
  simp only [Set.ofPred_mem_eq] at h2
  have h1' : ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure (hsh j ⁻¹' E)).toReal =
      uprob (fun O => hsh j O ∈ E) := h1
  rw [h1', h2]
  have hz : Word.zero w ≠ Word.ofNat w 1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hinj : Function.Injective (Sum.elim hp0 hp1 : Word w ⊕ Word w → (Fin 3 → Word w)) := by
    rintro (x | x) (y | y) hxy
    · have := congrFun hxy 0; simp [hp0] at this; rw [this]
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this hz
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this.symm hz
    · have := congrFun hxy 0; simp [hp1] at this; rw [this]
  have k1 := uprob_restrict (X := Word w) _ hinj
    (fun y => (fun k => (red w j (y (Sum.inl k)), red w j (y (Sum.inr k)))) ∈ E)
  have k2 := uprob_red (ι := Word w ⊕ Word w) hj
    (fun z => (fun k => (z (Sum.inl k), z (Sum.inr k))) ∈ E)
  let e : (Word w ⊕ Word w → Fin (2 ^ j)) ≃ (Word w → Fin (2 ^ j) × Fin (2 ^ j)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have k3 := uprob_equiv e (fun F => F ∈ E)
  have : uprob (fun O => hsh j O ∈ E) = uprob (fun F : Word w → Fin (2 ^ j) × Fin (2 ^ j) => F ∈ E) := by
    rw [← k3]
    exact k1.trans k2
  rw [this]; simp
variable {M : Machine w K} {fuel j : ℕ} {tb te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
  {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop}
end OblivRAMLib.TwoChoice
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
def VL (m c : ℕ) (l : List Bool) : Prop := l.length = m ∧ l.count true = c
instance instFlatC2 (m c : ℕ) (l : List Bool) : Decidable (VL m c l) := by unfold VL; infer_instance
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace OblivRAMLib2.SecXComb
variable {α : Type*}
variable {n : ℕ}
def InjP {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) : Prop :=
  (∀ p q i, A p = some i → A q = some i → p = q) ∧ (∀ p i, A p = some i → i ∈ St) ∧
    (∀ i ∈ St, ∃ p, A p = some i)
theorem e0_mem (St : Finset (Fin n)) (j : Fin St.card) : e0 St j ∈ St :=
  St.orderEmbOfFin_mem rfl j
theorem e0_inj (St : Finset (Fin n)) : Function.Injective (e0 St) :=
  (St.orderEmbOfFin rfl).injective
theorem e0_surj (St : Finset (Fin n)) (i : Fin n) (hi : i ∈ St) : ∃ j, e0 St j = i := by
  refine ⟨(St.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_⟩
  have := St.coe_orderIsoOfFin_apply rfl ((St.orderIsoOfFin rfl).symm ⟨i, hi⟩)
  simp only [OrderIso.apply_symm_apply] at this
  simp only [e0]; rw [← this]
theorem injP_canon {m : ℕ} (St : Finset (Fin n)) (hm : St.card ≤ m) : InjP St (canon m St) := by
  refine ⟨fun p q i hp hq => ?_, fun p i hp => ?_, fun i hi => ?_⟩
  · unfold canon at hp hq
    split_ifs at hp hq with h1 h2
    simp only [Option.some.injEq] at hp hq
    have := e0_inj St (hp.trans hq.symm)
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · unfold canon at hp; split_ifs at hp with h1
    simp only [Option.some.injEq] at hp; rw [← hp]; exact e0_mem St _
  · obtain ⟨j, hj⟩ := e0_surj St i hi
    refine ⟨⟨j, by omega⟩, ?_⟩
    simp only [canon, j.2, dif_pos]; rw [← hj]
theorem card_some {m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A) :
    Fintype.card {q // A q ≠ none} = St.card := by
  classical
  have hs : ∀ q : {q // A q ≠ none}, ∃ i, A q = some i := fun q => Option.ne_none_iff_exists'.mp q.2
  let f : {q // A q ≠ none} → St := fun q => ⟨Classical.choose (hs q),
    hA.2.1 q _ (Classical.choose_spec (hs q))⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have h' : Classical.choose (hs a) = Classical.choose (hs b) := congrArg Subtype.val h
      apply Subtype.ext
      apply hA.1 a b (Classical.choose (hs a)) (Classical.choose_spec (hs a))
      rw [h']; exact Classical.choose_spec (hs b)
    · intro ⟨i, hi⟩
      obtain ⟨p, hp⟩ := hA.2.2 i hi
      have hpn : A p ≠ none := by simp [hp]
      refine ⟨⟨p, hpn⟩, Subtype.ext ?_⟩
      have e : some i = some (Classical.choose (hs ⟨p, hpn⟩)) :=
        hp.symm.trans (Classical.choose_spec (hs ⟨p, hpn⟩))
      exact (Option.some.inj e).symm
  rw [Fintype.card_of_bijective hf]; simp
theorem trans_inj {m : ℕ} (St : Finset (Fin n)) (A A' : Fin m → Option (Fin n))
    (hA : InjP St A) (hA' : InjP St A') : ∃ τ : Equiv.Perm (Fin m), ∀ q, A (τ q) = A' q := by
  classical
  have hs : ∀ q : {q // A' q ≠ none}, ∃ i, A' q = some i := fun q =>
    Option.ne_none_iff_exists'.mp q.2
  have hp : ∀ q : {q // A' q ≠ none}, ∃ p, A p = A' q := by
    intro q
    obtain ⟨i, hi⟩ := hs q
    obtain ⟨p, hp⟩ := hA.2.2 i (hA'.2.1 q i hi)
    exact ⟨p, hp.trans hi.symm⟩
  let φ : {q // A' q ≠ none} → {p // A p ≠ none} := fun q =>
    ⟨Classical.choose (hp q), by rw [Classical.choose_spec (hp q)]; exact q.2⟩
  have hφ : ∀ q, A (φ q) = A' q := fun q => Classical.choose_spec (hp q)
  have bij : Function.Bijective φ := by
    constructor
    · intro a b h
      have e : A' a = A' b := by rw [← hφ a, ← hφ b, h]
      obtain ⟨i, hi⟩ := hs a
      exact Subtype.ext (hA'.1 a b i hi (e ▸ hi))
    · intro ⟨p, hpn⟩
      obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp hpn
      obtain ⟨q, hq⟩ := hA'.2.2 i (hA.2.1 p i hi)
      refine ⟨⟨q, by simp [hq]⟩, Subtype.ext ?_⟩
      exact hA.1 _ _ i ((hφ ⟨q, _⟩).trans hq) hi
  have hc : Fintype.card {q // ¬ (A' q ≠ none)} = Fintype.card {p // ¬ (A p ≠ none)} := by
    have c1 := Fintype.card_subtype_compl (fun q => A' q ≠ none)
    have c2 := Fintype.card_subtype_compl (fun q => A q ≠ none)
    rw [card_some St A hA] at c2; rw [card_some St A' hA'] at c1
    rw [c1, c2]
  let e2 := Fintype.equivOfCardEq hc
  let τf : Fin m → Fin m := fun q =>
    if h : A' q ≠ none then (φ ⟨q, h⟩).1 else (e2 ⟨q, h⟩).1
  have hτ : ∀ q, A (τf q) = A' q := by
    intro q
    by_cases h : A' q ≠ none
    · simp only [τf, dif_pos h]; exact hφ ⟨q, h⟩
    · simp only [τf, dif_neg h]
      have := (e2 ⟨q, h⟩).2
      push Not at h this
      rw [h, this]
  have inj : Function.Injective τf := by
    intro a b hab
    by_cases ha : A' a ≠ none
    · by_cases hb : A' b ≠ none
      · simp only [τf, dif_pos ha, dif_pos hb] at hab
        exact congrArg Subtype.val (bij.1 (Subtype.ext hab))
      · exfalso; have e1 := hτ a; have e2 := hτ b; rw [hab] at e1
        push Not at hb; rw [e1, hb] at e2; exact ha e2
    · by_cases hb : A' b ≠ none
      · exfalso; have e1 := hτ a; have e2 := hτ b; rw [hab] at e1
        push Not at ha; rw [e1, ha] at e2; exact hb e2.symm
      · simp only [τf, dif_neg ha, dif_neg hb] at hab
        exact congrArg Subtype.val ((e2.injective) (Subtype.ext hab))
  exact ⟨Equiv.ofBijective τf (Finite.injective_iff_bijective.mp inj), hτ⟩
end OblivRAMLib2.SecXComb
end
section
set_option autoImplicit false
namespace SmallX
open OblivRAMLib2.SecXComb
variable {n : ℕ}
abbrev GU (U : Finset (Fin n)) := {γ : Equiv.Perm (Fin n) // ∀ i, i ∉ U → γ i = i}
instance instFlatC3 (U : Finset (Fin n)) : Nonempty (GU U) := ⟨⟨1, fun _ _ => rfl⟩⟩
end SmallX
end
section
set_option autoImplicit false
namespace CombX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecX
variable {w n K : ℕ}
variable {Hk : Oracle w → Oracle w}
theorem BinSpec.stash_cells {M : Machine w K} {fuel j m s L : ℕ}
    {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ] {act : Equiv.Perm (Fin n) → Equiv.Perm Λ}
    {lay : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin m → Option (Fin n)}
    {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
    {θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {te : Trace} {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.BinSpec M Hk fuel j m s L Λ act lay stp ν Z κE θ' Rep te LT)
    (O : Oracle w) (I : Fin n → Elem w) (hD : DistinctKeys I) (hG : OblivHTSpec.GoodC j s (Hk O) I)
    {μ : PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w K × Mem w)}
    (hrun : (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
        M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))) =
        μ.map (fun x => some (x.2.2.1, x.2.2.2, x.2.1)))
    (hst : ∀ x ∈ μ.support, readArrAt (3 * n) m x.2.2.2 =
      placeArr I (stp (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) x.1.1 ∘ ⇑x.1.2))
    (x : (Λ × Equiv.Perm (Fin m)) × Trace × Regs w K × Mem w) (hx : x ∈ μ.support)
    (i : Fin m) (c : Fin 3) :
    x.2.2.2 (3 * n + 3 * i.val + c.val) =
      encElem (placeArr I (stp (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) x.1.1 ∘ ⇑x.1.2) i) c := by
  have h1 : some (x.2.2.1, x.2.2.2, x.2.1) ∈
      (μ.map (fun x => some (x.2.2.1, x.2.2.2, x.2.1))).support :=
    (PMF.mem_support_map_iff _ _ _).2 ⟨x, hx, rfl⟩
  rw [← hrun] at h1
  obtain ⟨π, -, hπ⟩ := (PMF.mem_support_bind_iff _ _ _).1 h1
  rw [S.stashEnc O I hD hG π _ _ _ hπ i c, hst x hx]
end CombX
end
section
set_option autoImplicit false
namespace CombX.SetCall
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl OblivRAMLib2.SecX SmallX
variable {w : ℕ}
def retS (c : CallS w) (s : Regs w 990) (ri : Regs w 960) (k : ℕ) : Regs w 990 :=
  c.ret (setCnt (ext s ri) k)
theorem post_setCnt (c : CallS w) (s : Regs w 990) (x : ℕ) (hx : x < 2 ^ w * 2 ^ w)
    (ri : Regs w 960) (k : ℕ) : post c (setCnt s x) ri k = retS c s ri (x + k) := by
  unfold post retS
  rw [cnt_setCnt _ _ hx, setCnt_ext_congr (hiEq_setCnt s x)]
theorem rd_update_hi (r : Regs w 990) (j : Fin (990 + 3)) (hj : 963 ≤ j.val) (v : Word w) :
    rd h960 (Function.update r j v) = rd h960 r := by
  funext i
  simp only [rd]
  rw [Function.update_of_ne]
  intro e
  have := congrArg Fin.val e
  simp at this
  omega
theorem rd_ext' (r : Regs w 990) (x : Regs w 960) : rd h960 (ext r x) = x := rd_ext h960 r x
section gen
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem run_enter (f : ℕ) (r : Regs w 990) (mem : Mem w) (s : Regs w 990) (hPr : P r = none)
    (hc : ctl0 r = .sample 1 Nat.one_pos (fun _ => s)) (hD : D s = false) :
    (gM P D Cm Sm ctl0).run O (1 + f) r mem = (gM P D Cm Sm ctl0).run O f (setCnt s (cnt r)) mem := by
  have hdet := det_skip (D := D) (Cm := Cm) (Sm := Sm) O r mem (fun _ => s) hPr hc
  rw [run_det hdet f]
  have hfix : fixS D s (cnt r) = setCnt s (cnt r) := by simp [fixS, hD]
  rw [hfix, appendOut_nil, PMF.map_id]
theorem setcall_map {α : Type*} (hP : CtlDep P) (c : CallS w) (hC : c.C < 2 ^ w * 2 ^ w)
    (f f2 : ℕ) (r : Regs w 990) (mem : Mem w) (s : Regs w 990) (hPr : P r = none)
    (hc : ctl0 r = .sample 1 Nat.one_pos (fun _ => s)) (hD : D s = false) (hPs : P s = some c)
    (ri0 : Regs w 960) (hs : rd h960 s = ri0) (μ : PMF α) (g : α → Regs w 960 × Mem w × Trace)
    (he : c.M.run O f ri0 (view c.base c.Sp mem) = μ.map (fun x => some (g x)))
    (hg : ∀ x ∈ μ.support, (∀ e ∈ (g x).2.2, e.2 < c.Sp) ∧ cnt r + (g x).2.2.length ≤ c.C ∧
      none ∉ ((gM P D Cm Sm ctl0).run O f2 (retS c s (g x).1 (cnt r + (g x).2.2.length))
        (merge c.base c.Sp mem (g x).2.1)).support) :
    (gM P D Cm Sm ctl0).run O (1 + (f + 1 + f2)) r mem =
      μ.bind fun x => ((gM P D Cm Sm ctl0).run O f2 (retS c s (g x).1 (cnt r + (g x).2.2.length))
        (merge c.base c.Sp mem (g x).2.1)).map (Machine.appendOut (relT c.base (g x).2.2)) := by
  have hcl := cnt_lt r
  rw [run_enter O _ r mem s hPr hc hD]
  have hP1 : P (setCnt s (cnt r)) = some c := (hP _ _ (hiEq_setCnt s _)).trans hPs
  have hrd : rd h960 (setCnt s (cnt r)) = ri0 := by rw [rd_setCnt, hs]
  have := run_call_map P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2 (setCnt s (cnt r))
    mem hP1 μ g (by rw [hrd]; exact he) (fun x hx => by
      obtain ⟨h1, h2, h3⟩ := hg x hx
      exact ⟨h1, by rw [cnt_setCnt _ _ hcl]; exact h2, by rw [post_setCnt c s _ hcl]; exact h3⟩)
  simp only [post_setCnt c s _ hcl] at this
  exact this
end gen
end CombX.SetCall
end
section
set_option autoImplicit false
namespace CombX.Look
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall OblivRAMLib2.SecX SmallX
variable {w : ℕ}
section regs
variable (hw : 16 ≤ w)
include hw
theorem small_lt {k : ℕ} (hk : k < 65536) : k < 2 ^ w :=
  lt_of_lt_of_le hk (by
    calc 65536 = 2 ^ 16 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
theorem wd_val {k : ℕ} (hk : k < 65536) : (wd w k).val = k := Nat.mod_eq_of_lt (small_lt hw hk)
theorem wd_ne {a b : ℕ} (ha : a < 65536) (hb : b < 65536) (h : a ≠ b) : wd w a ≠ wd w b := by
  intro e; apply h; rw [← wd_val hw ha, ← wd_val hw hb, e]
theorem pcv_setPc (r : Regs w 990) {k : ℕ} (hk : k < 65536) : pcv (setPc r k) = k := by
  unfold pcv setPc; rw [Function.update_self]; exact wd_val hw hk
end regs
theorem wd_zero' : wd w 0 = Word.zero w := by ext; simp [wd, Word.ofNat, Word.zero]
theorem ext_hi (r : Regs w 990) (x : Regs w 960) (i : Fin (990 + 3)) (hi : 963 ≤ i.val) :
    ext r x i = r i := by
  simp only [ext]; rw [dif_neg (by omega)]
theorem ext_lo (r : Regs w 990) (x : Regs w 960) (i : Fin (990 + 3)) (hi : i.val < 963) :
    ext r x i = x ⟨i.val, hi⟩ := by
  simp only [ext]; rw [dif_pos hi]
theorem setCnt_hi (r : Regs w 990) (k : ℕ) (i : Fin (990 + 3)) (hi : 965 ≤ i.val) :
    setCnt r k i = r i := hiEq_setCnt r k i hi
theorem setCnt_lo (r : Regs w 990) (k : ℕ) (i : Fin (990 + 3)) (hi : i.val < 963) :
    setCnt r k i = r i := by
  unfold setCnt
  rw [Function.update_of_ne, Function.update_of_ne]
  · intro e; subst e; simp [iLo] at hi
  · intro e; subst e; simp [iHi] at hi
theorem pcv_setCnt (r : Regs w 990) (k : ℕ) : pcv (setCnt r k) = pcv r := by
  unfold pcv; rw [setCnt_hi r k pcR (by simp [pcR])]
theorem cnt_update (r : Regs w 990) (i : Fin (990 + 3)) (hi : i.val < 963 ∨ 965 ≤ i.val)
    (v : Word w) : cnt (Function.update r i v) = cnt r := by
  unfold cnt
  rw [Function.update_of_ne, Function.update_of_ne]
  · intro e; subst e; simp [iLo] at hi
  · intro e; subst e; simp [iHi] at hi
theorem cnt_setPc (r : Regs w 990) (k : ℕ) : cnt (setPc r k) = cnt r :=
  cnt_update r pcR (Or.inr (by simp [pcR])) _
theorem gstep {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
    {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (r : Regs w 990) (h : P r = none) :
    (gM P D Cm Sm ctl0).step r = guardOp D Cm Sm r (ctl0 r) := by
  unfold gM; exact callM_step_ctl _ _ r h
section calls
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem some_mem_uniform_map {α β : Type} [Fintype α] [Nonempty α] (g : α → β) (a : α) :
    g a ∈ ((PMF.uniformOfFintype α).map g).support := by
  rw [PMF.support_map]; exact ⟨a, PMF.mem_support_uniformOfFintype a, rfl⟩
theorem callX (c : CallS w) {n j f : ℕ} {H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j)}
    {Rep : Oracle w → (Fin n → Elem w) → Regs w 960 → Mem w → Prop}
    {te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
    (S : LkX c.M f j H Rep te LT) (hP : CtlDep P) (hC : c.C < 2 ^ w * 2 ^ w)
    (f2 : ℕ) (y : Regs w 990) (mem : Mem w) (hy : P y = some c) (fl : Bool) (kk cw : Word w)
    (hcw : cw = Word.ofNat w 1 ∨ cw = Word.ofNat w 2)
    (hcmd : rd h960 y = setIn (fun _ => Word.zero w)
      (if fl then lookupCmd none else ![Word.ofNat w 1, kk, cw]))
    (X : Fin n → Elem w) (hR : Rep O X (fun _ => Word.zero w) (view c.base c.Sp mem))
    (ha : ∀ b, ∀ e ∈ LT b, e.2 < c.Sp) (hb : ∀ b, cnt y + (LT b).length ≤ c.C)
    (hn : ∀ b r' m', Rep O (if fl then X else unvisited X [some kk]) r' m' →
      none ∉ ((gM P D Cm Sm ctl0).run O f2 (post c y r' (LT b).length)
        (merge c.base c.Sp mem m')).support) :
    ∃ G : Fin (2 ^ j) × Fin (2 ^ j) → Regs w 960 × Mem w,
      (∀ b, answer (G b).1 = (if fl then none else idealAnswer X (some kk)) ∧
        Rep O (if fl then X else unvisited X [some kk]) (G b).1 (G b).2 ∧
        view c.base c.Sp (merge c.base c.Sp mem (G b).2) = (G b).2) ∧
      (gM P D Cm Sm ctl0).run O (f + 1 + f2) y mem =
        (lawU fl (H O kk)).bind fun b =>
          ((gM P D Cm Sm ctl0).run O f2 (post c y (G b).1 (LT b).length)
            (merge c.base c.Sp mem (G b).2)).map (Machine.appendOut (relT c.base (LT b))) := by
  cases fl with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hcmd hn ⊢
    obtain ⟨r', m', hrun, hans, hR'⟩ := S.lookup O X _ _ kk cw hcw hR
    refine ⟨fun _ => (r', m'), fun _ => ⟨hans, hR', ?_⟩, ?_⟩
    · exact view_merge_run c.M O f c.base c.Sp mem (rd h960 y) r' m' (LT (H O kk))
        (by rw [hcmd, hrun]; simp) (ha _)
    · have := run_call_pure P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2 y mem hy r' m'
        (LT (H O kk)) (by rw [hcmd]; exact hrun) (ha _) (hb _) (hn _ r' m' hR')
      rw [lawU, if_neg (by simp), PMF.pure_bind]
      exact this
  | true =>
    simp only [if_true] at hcmd hn ⊢
    obtain ⟨g, hrun, hg⟩ := S.lookupNone O X _ _ hR
    refine ⟨g, fun b => ⟨(hg b).1, (hg b).2, ?_⟩, ?_⟩
    · exact view_merge_run c.M O f c.base c.Sp mem (rd h960 y) (g b).1 (g b).2 (LT b)
        (by rw [hcmd, hrun]; exact some_mem_uniform_map _ b) (ha b)
    · have := run_call_map P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2 y mem hy
        (PMF.uniformOfFintype _) (fun b => ((g b).1, (g b).2, LT b)) (by rw [hcmd]; exact hrun)
        (fun b _ => ⟨ha b, hb b, hn b _ _ (hg b).2⟩)
      rw [lawU, if_pos rfl]
      exact this
theorem callB2 (c : CallS w) {n f j m₁ L : ℕ} {H : Oracle w → Word w → Bins j}
    {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin n) → Equiv.Perm Λ₁}
    {lay : (Fin n → Option (Bins j)) → Λ₁ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (Bins j)) → Λ₁ → Fin m₁ → Option (Fin n)}
    {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
    {θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w 960 → Mem w → Prop}
    {Good : Oracle w → (Fin n → Elem w) → Prop} {te : Trace} {LT : Bins j → Trace}
    (S : CombX.SpecB2 c.M f j m₁ L H Λ₁ act lay stp ν Z κE θ' Rep Good te LT)
    (hP : CtlDep P) (hC : c.C < 2 ^ w * 2 ^ w)
    (f2 : ℕ) (y : Regs w 990) (mem : Mem w) (hy : P y = some c) (fl : Bool) (kk : Word w)
    (hcmd : rd h960 y = setIn (fun _ => Word.zero w)
      (if fl then lookupCmd none else lookupCmd (some kk)))
    (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w)
    (hR : Rep O ℓ X (fun _ => Word.zero w) (view c.base c.Sp mem))
    (ha : ∀ b, ∀ e ∈ LT b, e.2 < c.Sp) (hb : ∀ b, cnt y + (LT b).length ≤ c.C)
    (hn : ∀ b r' m', Rep O ℓ (if fl then X else unvisited X [some kk]) r' m' →
      none ∉ ((gM P D Cm Sm ctl0).run O f2 (post c y r' (LT b).length)
        (merge c.base c.Sp mem m')).support) :
    ∃ G : Bins j → Regs w 960 × Mem w,
      (∀ b, answer (G b).1 = (if fl then none else idealAnswer X (some kk)) ∧
        Rep O ℓ (if fl then X else unvisited X [some kk]) (G b).1 (G b).2 ∧
        view c.base c.Sp (merge c.base c.Sp mem (G b).2) = (G b).2) ∧
      (gM P D Cm Sm ctl0).run O (f + 1 + f2) y mem =
        (lawU fl (H O kk)).bind fun b =>
          ((gM P D Cm Sm ctl0).run O f2 (post c y (G b).1 (LT b).length)
            (merge c.base c.Sp mem (G b).2)).map (Machine.appendOut (relT c.base (LT b))) := by
  cases fl with
  | false =>
    simp only [Bool.false_eq_true, if_false] at hcmd hn ⊢
    obtain ⟨r', m', hrun, hans, hR'⟩ := S.lookup O ℓ X _ _ kk hR
    refine ⟨fun _ => (r', m'), fun _ => ⟨hans, hR', ?_⟩, ?_⟩
    · exact view_merge_run c.M O f c.base c.Sp mem (rd h960 y) r' m' (LT (H O kk))
        (by rw [hcmd, hrun]; simp) (ha _)
    · have := run_call_pure P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2 y mem hy r' m'
        (LT (H O kk)) (by rw [hcmd]; exact hrun) (ha _) (hb _) (hn _ r' m' hR')
      rw [lawU, if_neg (by simp), PMF.pure_bind]
      exact this
  | true =>
    simp only [if_true] at hcmd hn ⊢
    obtain ⟨g, hrun, hg⟩ := S.lookupNone O ℓ X _ _ hR
    refine ⟨g, fun b => ⟨(hg b).1, (hg b).2, ?_⟩, ?_⟩
    · exact view_merge_run c.M O f c.base c.Sp mem (rd h960 y) (g b).1 (g b).2 (LT b)
        (by rw [hcmd, hrun]; exact some_mem_uniform_map _ b) (ha b)
    · have := run_call_map P (fun r => guardOp D Cm Sm r (ctl0 r)) O hP c hC f f2 y mem hy
        (PMF.uniformOfFintype _) (fun b => ((g b).1, (g b).2, LT b)) (by rw [hcmd]; exact hrun)
        (fun b _ => ⟨ha b, hb b, hn b _ _ (hg b).2⟩)
      rw [lawU, if_pos rfl]
      exact this
end calls
theorem dn_fin (hw : 16 ≤ w) (x : Regs w 990) : dn (fin x) = true := by
  simp only [dn, decide_eq_true_eq]
  constructor
  · exact pcv_setPc hw _ (by norm_num)
  · unfold fin setPc; rw [Function.update_of_ne (by decide), Function.update_self]
theorem dn_setCnt (x : Regs w 990) (k : ℕ) : dn (setCnt x k) = dn x := by
  simp only [dn, pcv_setCnt, setCnt_lo x k 2 (by decide)]
section phases
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
include h
theorem ph15 (x : Regs w 990) (mem : Mem w) (hx : pcv x = 15) :
    (gM P dn Cm Sm ctl0).run O 2 x mem = PMF.pure (some (setCnt (fin x) 0, mem, [])) := by
  have hw := h.hw
  have hPx : P x = none := by rw [h.pSel x (Or.inr (by omega)) (fun h12 => by omega)]; simp [lookP, hx]
  have hc : ctl0 x = .sample 1 Nat.one_pos (fun _ => fin x) := by
    rw [h.ctl x (by omega)]; simp [lookCtl, hx]
  have hst : (gM P dn Cm Sm ctl0).step x = .sample 1 Nat.one_pos (fun _ => setCnt (fin x) 0) := by
    rw [gstep x hPx, hc]; simp [guardOp, fixS, dn_fin h.hw]
  rw [show 2 = 1 + 1 from rfl, run_succ_skip _ _ _ _ _ hst]
  have hz : dn (setCnt (fin x) 0) = true := by rw [dn_setCnt, dn_fin h.hw]
  have hPz : P (setCnt (fin x) 0) = none := by
    have h0 : pcv (setCnt (fin x) 0) = 0 := by
      rw [pcv_setCnt]; exact pcv_setPc hw _ (by norm_num)
    rw [h.pSel _ (Or.inl h0) (fun h12 => by omega)]; simp [lookP, h0]
  rw [run_succ_halt _ _ _ _ _ (by rw [gstep _ hPz, h.halt _ hz]; rfl)]
end phases
def finC (p : LkP w) (x : Regs w 990) (rC : Regs w 960) (k : ℕ) : Regs w 990 :=
  setCnt (fin (post (combC p) (setCnt (s14 x) (cnt x)) rC k)) 0
theorem pcv_post_ret (hw : 16 ≤ w) (y : Regs w 990) (ri : Regs w 960) (k : ℕ) (j : ℕ)
    (hj : j < 65536) : pcv (setPc (setCnt (ext y ri) k) j) = j := pcv_setPc hw _ hj
theorem rd_s14 (x : Regs w 990) :
    rd h960 (setCnt (s14 x) (cnt x)) =
      setIn (fun _ => Word.zero w) (combCmd (x kR) (x cR) (x pFR)) := by
  rw [rd_setCnt]
  unfold s14 setPc
  rw [rd_update_hi _ _ (by simp [pcR]), win, rd_ext']
theorem combCmd_eq (k c pf : Word w) :
    combCmd k c pf = (if decide (freshT c pf) then lookupCmd none
      else ![Word.ofNat w 1, k, if c = wd w 3 then wd w 2 else wd w 1]) := by
  unfold combCmd
  by_cases h1 : freshT c pf
  · simp [h1]
  · simp only [h1, if_false, decide_false, Bool.false_eq_true]
    by_cases h2 : c = wd w 3
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2]; rfl
section phases2
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
include h
theorem stepCtl (x : Regs w 990) (hx : pcv x = 11 ∨ pcv x = 13 ∨ pcv x = 15) :
    P x = none ∧ ctl0 x = lookCtl p x := by
  refine ⟨?_, h.ctl x (by omega)⟩
  rw [h.pSel x (Or.inr (by omega)) (fun h12 => by omega)]
  rcases hx with hx | hx | hx <;> simp [lookP, hx]
theorem phC {nC jC fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
    {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
    {teC : Trace}
    {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (x : Regs w 990) (mem : Mem w) (hx : pcv x = 13) (XC : Fin nC → Elem w)
    (hR : RepC O XC (fun _ => Word.zero w) (view p.bC p.SpC mem))
    (ha : ∀ b, ∀ e ∈ LTC b, e.2 < p.SpC) (hb : ∀ b, cnt x + (LTC b).length ≤ p.Cl) :
    ∃ G : Fin (2 ^ jC) × Fin (2 ^ jC) → Regs w 960 × Mem w,
      (∀ b, answer (G b).1 = (if decide (freshT (x cR) (x pFR)) then none
          else idealAnswer XC (some (x kR))) ∧
        RepC O (if decide (freshT (x cR) (x pFR)) then XC else unvisited XC [some (x kR)])
          (G b).1 (G b).2 ∧
        view p.bC p.SpC (merge p.bC p.SpC mem (G b).2) = (G b).2) ∧
      (gM P dn Cm Sm ctl0).run O (1 + (fC + 1 + 2)) x mem =
        (lawU (decide (freshT (x cR) (x pFR))) (HC O (x kR))).bind fun b =>
          PMF.pure (some (finC p x (G b).1 (LTC b).length, merge p.bC p.SpC mem (G b).2,
            relT p.bC (LTC b))) := by
  have hw := h.hw
  obtain ⟨hPx, hc0⟩ := stepCtl h x (Or.inr (Or.inl hx))
  have hc : ctl0 x = .sample 1 Nat.one_pos (fun _ => s14 x) := by rw [hc0]; simp [lookCtl, hx]
  have h14 : pcv (s14 x) = 14 := pcv_setPc hw _ (by norm_num)
  have hD : dn (s14 x) = false := by simp [dn, h14]
  rw [run_enter O _ x mem (s14 x) hPx hc hD]
  set y := setCnt (s14 x) (cnt x) with hy_def
  have hpy : pcv y = 14 := by rw [hy_def, pcv_setCnt, h14]
  have hPy : P y = some (combC p) := by rw [h.pSel y (Or.inr (by omega)) (fun h12 => by omega)]; simp [lookP, hpy]
  have hcy : cnt y = cnt x := cnt_setCnt _ _ (cnt_lt x)
  have hcmd := rd_s14 x
  rw [combCmd_eq] at hcmd
  have hcw : (if x cR = wd w 3 then wd w 2 else wd w 1) = Word.ofNat w 1 ∨
      (if x cR = wd w 3 then wd w 2 else wd w 1) = Word.ofNat w 2 := by
    split_ifs
    · right; rfl
    · left; rfl
  have hfin : ∀ (r' : Regs w 960) (k : ℕ) (m' : Mem w),
      (gM P dn Cm Sm ctl0).run O 2 (post (combC p) y r' k) m' =
        PMF.pure (some (setCnt (fin (post (combC p) y r' k)) 0, m', [])) := fun r' k m' =>
    ph15 O h _ m' (pcv_post_ret hw _ _ _ 15 (by norm_num))
  obtain ⟨G, hG, hrun⟩ := callX O (combC p) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) SC
    h.ctlDep h.clw 2 y mem hPy (decide (freshT (x cR) (x pFR))) (x kR) _ hcw hcmd XC hR ha
    (fun b => by rw [hcy]; exact hb b)
    (fun b r' m' _ => by rw [hfin]; simp)
  refine ⟨G, hG, ?_⟩
  rw [hrun]
  congr 1
  funext b
  rw [hfin, PMF.pure_map]
  simp [Machine.appendOut, finC, y]; rfl
end phases2
theorem none_not_mem_bind_pure {α β : Type} (μ : PMF α) (f : α → β) :
    none ∉ (μ.bind fun a => PMF.pure (some (f a))).support := by
  simp [PMF.support_bind]
theorem ctlReg_post (y : Regs w 990) (ri : Regs w 960) (k j : ℕ) (i : Fin (990 + 3))
    (hi : 965 ≤ i.val) (hpc : i ≠ pcR) : setPc (setCnt (ext y ri) k) j i = y i := by
  unfold setPc
  rw [Function.update_of_ne hpc, setCnt_hi _ _ _ hi, ext_hi _ _ _ (by omega)]
theorem cnt_post_ret (y : Regs w 990) (ri : Regs w 960) (k j : ℕ) (hk : k < 2 ^ w * 2 ^ w) :
    cnt (setPc (setCnt (ext y ri) k) j) = k := by rw [cnt_setPc, cnt_setCnt _ _ hk]
theorem s12_reg (x : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) :
    s12 x u cmd cR = x cR ∧ s12 x u cmd pFR = x 0 ∧ s12 x u cmd kR = x kR ∧
      s12 x u cmd uR = wd w u := by
  unfold s12 setPc rec11 win
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [pcR, cR, pFR, kR, uR, pVR, ext]
theorem rd_s12 (x : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) (k : ℕ) :
    rd h960 (setCnt (s12 x u cmd) k) = setIn (fun _ => Word.zero w) cmd := by
  rw [rd_setCnt]
  unfold s12 setPc
  rw [rd_update_hi _ _ (by simp [pcR]), rd_update_hi _ _ (by simp [uR]), win, rd_ext']
section phases3
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodC : Oracle w → (Fin nC → Elem w) → Prop}
  {StC : Oracle w → (Fin nC → Elem w) → Finset (Fin nC)} {tbC teC : Trace}
  {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
def x13 (p : LkP w) (x : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) (rB : Regs w 960) (k : ℕ) :
    Regs w 990 :=
  post (binC p u) (setCnt (s12 x u cmd) (cnt x)) rB k
include h
theorem phB_at (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (x : Regs w 990) (mem : Mem w) (hx : pcv x = 11) (u : Fin p.B) (fl : Bool)
    (hfl : fl = decide (freshT (x cR) (x 0)))
    (ℓ : Fin LB → Option (Fin nB)) (X : Fin nB → Elem w) (XC : Fin nC → Elem w)
    (hRB : RepB O ℓ X (fun _ => Word.zero w) (view (p.bB + u * p.SpB) p.SpB mem))
    (hRC : RepC O XC (fun _ => Word.zero w) (view p.bC p.SpC mem))
    (hlay : p.bB + p.B * p.SpB ≤ p.bC)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ b c, cnt x + (LTB b).length + (LTC c).length ≤ p.Cl) :
    ∃ (GB : Bins jB → Regs w 960 × Mem w)
      (GC : Bins jB → Fin (2 ^ jC) × Fin (2 ^ jC) → Regs w 960 × Mem w),
      (∀ b, answer (GB b).1 = (if fl then none else idealAnswer X (some (x kR))) ∧
        RepB O ℓ (if fl then X else unvisited X [some (x kR)]) (fun _ => Word.zero w) (GB b).2 ∧
        view (p.bB + u * p.SpB) p.SpB (merge (p.bB + u * p.SpB) p.SpB mem (GB b).2) = (GB b).2) ∧
      (∀ b c, answer (GC b c).1 = (if fl then none else idealAnswer XC (some (x kR))) ∧
        RepC O (if fl then XC else unvisited XC [some (x kR)]) (GC b c).1 (GC b c).2 ∧
        view p.bC p.SpC (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem (GB b).2)
          (GC b c).2) = (GC b c).2) ∧
      (gM P dn Cm Sm ctl0).run O (fB + 1 + (1 + (fC + 1 + 2)))
          (setCnt (s12 x u (if fl then lookupCmd none else lookupCmd (some (x kR)))) (cnt x)) mem =
        (lawU fl (HB O (x kR))).bind fun b => (lawU fl (HC O (x kR))).bind fun c =>
          PMF.pure (some (finC p (x13 p x u (if fl then lookupCmd none else lookupCmd (some (x kR)))
              (GB b).1 (LTB b).length) (GC b c).1 (LTC c).length,
            merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem (GB b).2) (GC b c).2,
            relT (p.bB + u * p.SpB) (LTB b) ++ relT p.bC (LTC c))) := by
  have hw := h.hw
  set cmd := (if fl then lookupCmd none else lookupCmd (some (x kR))) with hcmd_def
  set y := setCnt (s12 x u cmd) (cnt x) with hy_def
  have hpy : pcv y = 12 := by rw [hy_def, pcv_setCnt]; exact pcv_setPc hw _ (by norm_num)
  obtain ⟨r1, r2, r3, r4⟩ := s12_reg x u cmd
  have huv : (y uR).val = u.val := by
    rw [hy_def, setCnt_hi _ _ _ (by simp [uR]), r4]
    exact Nat.mod_eq_of_lt (lt_trans u.isLt h.hBw)
  have hPy : P y = some (binC p u) := by
    rw [h.pSel y (Or.inr (by omega)) (fun _ => by rw [huv]; exact u.isLt)]; simp [lookP, hpy, huv]
  have hcy : cnt y = cnt x := cnt_setCnt _ _ (cnt_lt x)
  have hcmd : rd h960 y = setIn (fun _ => Word.zero w)
      (if fl then lookupCmd none else lookupCmd (some (x kR))) := rd_s12 x u cmd _
  have hdisj : p.bB + u * p.SpB + p.SpB ≤ p.bC := by
    have : (u.val + 1) * p.SpB ≤ p.B * p.SpB := Nat.mul_le_mul_right _ u.isLt
    rw [Nat.add_mul, one_mul] at this; omega
  have hC13 : ∀ (r' : Regs w 960) (b : Bins jB) (m' : Mem w),
      ∃ GCb : Fin (2 ^ jC) × Fin (2 ^ jC) → Regs w 960 × Mem w,
        (∀ c, answer (GCb c).1 = (if fl then none else idealAnswer XC (some (x kR))) ∧
          RepC O (if fl then XC else unvisited XC [some (x kR)]) (GCb c).1 (GCb c).2 ∧
          view p.bC p.SpC (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem m') (GCb c).2) =
            (GCb c).2) ∧
        (gM P dn Cm Sm ctl0).run O (1 + (fC + 1 + 2)) (x13 p x u cmd r' (LTB b).length)
            (merge (p.bB + u * p.SpB) p.SpB mem m') =
          (lawU fl (HC O (x kR))).bind fun c =>
            PMF.pure (some (finC p (x13 p x u cmd r' (LTB b).length) (GCb c).1 (LTC c).length,
              merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem m') (GCb c).2,
              relT p.bC (LTC c))) := by
    intro r' b m'
    set z := x13 p x u cmd r' (LTB b).length with hz
    have hKb : cnt y + (LTB b).length < 2 ^ w * 2 ^ w := by
      rw [hcy]; exact lt_of_le_of_lt (le_trans (Nat.le_add_right _ _) (hb b (Classical.arbitrary _)))
        h.clw
    have hzp : pcv z = 13 := by
      rw [hz]; exact pcv_setPc hw _ (by norm_num)
    have hzc : cnt z = cnt x + (LTB b).length := by
      rw [hz, x13, ← hy_def]; unfold post binC; dsimp only
      rw [cnt_post_ret _ _ _ _ hKb, hcy]
    have hzR : ∀ i : Fin (990 + 3), 965 ≤ i.val → i ≠ pcR → z i = y i := fun i hi hpc => by
      rw [hz, x13, ← hy_def]; unfold post binC; dsimp only; exact ctlReg_post _ _ _ _ i hi hpc
    have zc : z cR = x cR := by rw [hzR cR (by simp [cR]) (by decide), hy_def,
      setCnt_hi _ _ _ (by simp [cR]), r1]
    have zp : z pFR = x 0 := by rw [hzR pFR (by simp [pFR]) (by decide), hy_def,
      setCnt_hi _ _ _ (by simp [pFR]), r2]
    have zk : z kR = x kR := by rw [hzR kR (by simp [kR]) (by decide), hy_def,
      setCnt_hi _ _ _ (by simp [kR]), r3]
    have hRC' : RepC O XC (fun _ => Word.zero w)
        (view p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem m')) := by
      rw [view_merge_disj _ _ _ _ (Or.inr hdisj)]; exact hRC
    obtain ⟨G, hG, hrun⟩ := phC O h SC z _ hzp XC hRC' haC (fun c => by
      rw [hzc]; exact hb b c)
    rw [zc, zp, zk, ← hfl] at hG hrun
    exact ⟨G, hG, hrun⟩
  choose GC hGC hrunC using hC13
  obtain ⟨GB, hGB, hrunB⟩ := callB2 O (binC p u) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) SB
    h.ctlDep h.clw (1 + (fC + 1 + 2)) y mem hPy fl (x kR) hcmd ℓ X hRB haB
    (fun b => by rw [hcy]; exact le_trans (Nat.le_add_right _ _) (hb b (Classical.arbitrary _)))
    (fun b r' m' _ => by
      have := hrunC r' b m'
      simp only [x13, ← hy_def] at this
      simp only [binC] at this ⊢
      rw [this]; exact none_not_mem_bind_pure _ _)
  refine ⟨GB, fun b => GC (GB b).1 b (GB b).2, fun b => ⟨(hGB b).1, hB0 _ _ _ _ (hGB b).2.1,
    (hGB b).2.2⟩, fun b c => hGC (GB b).1 b (GB b).2 c, ?_⟩
  rw [hrunB]
  congr 1
  funext b
  have := hrunC (GB b).1 b (GB b).2
  simp only [x13, ← hy_def] at this
  simp only [binC] at this ⊢
  rw [this, PMF.map_bind]
  congr 1
  funext c
  rw [PMF.pure_map]
  simp [Machine.appendOut, x13, ← hy_def, binC]
theorem phB (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (x : Regs w 990) (mem : Mem w) (hx : pcv x = 11)
    (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (X : Fin p.B → Fin nB → Elem w) (XC : Fin nC → Elem w)
    (hRB : ∀ u : Fin p.B, RepB O (ℓ u) (X u) (fun _ => Word.zero w)
      (view (p.bB + u * p.SpB) p.SpB mem))
    (hRC : RepC O XC (fun _ => Word.zero w) (view p.bC p.SpC mem))
    (hlay : p.bB + p.B * p.SpB ≤ p.bC)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ b c, cnt x + (LTB b).length + (LTC c).length ≤ p.Cl) :
    ∃ (GB : Fin p.B → Bins jB → Regs w 960 × Mem w)
      (GC : Fin p.B → Bins jB → Fin (2 ^ jC) × Fin (2 ^ jC) → Regs w 960 × Mem w),
      (∀ u b, answer (GB u b).1 = (if decide (freshT (x cR) (x 0)) then none
          else idealAnswer (X u) (some (x kR))) ∧
        RepB O (ℓ u) (if decide (freshT (x cR) (x 0)) then X u else unvisited (X u) [some (x kR)])
          (fun _ => Word.zero w) (GB u b).2 ∧
        view (p.bB + u * p.SpB) p.SpB (merge (p.bB + u * p.SpB) p.SpB mem (GB u b).2) =
          (GB u b).2) ∧
      (∀ u b c, answer (GC u b c).1 = (if decide (freshT (x cR) (x 0)) then none
          else idealAnswer XC (some (x kR))) ∧
        RepC O (if decide (freshT (x cR) (x 0)) then XC else unvisited XC [some (x kR)])
          (GC u b c).1 (GC u b c).2 ∧
        view p.bC p.SpC (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem (GB u b).2)
          (GC u b c).2) = (GC u b c).2) ∧
      (gM P dn Cm Sm ctl0).run O (1 + (fB + 1 + (1 + (fC + 1 + 2)))) x mem =
        (lawU (decide (freshT (x cR) (x 0))) (ukey p O (x kR))).bind fun u =>
        (lawU (decide (freshT (x cR) (x 0))) (HB O (x kR))).bind fun b =>
        (lawU (decide (freshT (x cR) (x 0))) (HC O (x kR))).bind fun c =>
          PMF.pure (some (finC p (x13 p x u (if decide (freshT (x cR) (x 0)) then lookupCmd none
                else lookupCmd (some (x kR))) (GB u b).1 (LTB b).length) (GC u b c).1 (LTC c).length,
            merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB mem (GB u b).2) (GC u b c).2,
            relT (p.bB + u * p.SpB) (LTB b) ++ relT p.bC (LTC c))) := by
  have hw := h.hw
  set fl := decide (freshT (x cR) (x 0)) with hfl
  have hat := fun u => phB_at (Cm := Cm) (Sm := Sm) O h SB SC hB0 x mem hx u fl hfl (ℓ u) (X u) XC (hRB u) hRC hlay haB
    haC hb
  choose GB GC hGB hGC hrun using hat
  refine ⟨GB, GC, hGB, hGC, ?_⟩
  obtain ⟨hPx, hc0⟩ := stepCtl h x (Or.inl hx)
  have h12 : ∀ u cmd, dn (s12 x u cmd) = false := fun u cmd => by
    simp [dn, s12, pcv_setPc hw _ (show 12 < 65536 by norm_num)]
  rw [Nat.add_comm 1]
  cases hf : fl with
  | true =>
    have hft : freshT (x cR) (x 0) := by rw [hfl] at hf; simpa using hf
    have hc : ctl0 x = .sample p.B p.hB (fun u => s12 x u.val (lookupCmd none)) := by
      rw [hc0]; simp [lookCtl, hx, hft]
    have hst : (gM P dn Cm Sm ctl0).step x =
        .sample p.B p.hB (fun u => setCnt (s12 x u.val (lookupCmd none)) (cnt x)) := by
      rw [gstep x hPx, hc]; simp [guardOp, fixS, h12]
    rw [run_succ_sample _ _ _ _ _ hst, lawU, if_pos rfl]
    congr 1
    funext u
    have := hrun u
    rw [hf] at this
    simp only [if_true] at this
    exact this
  | false =>
    have hft : ¬ freshT (x cR) (x 0) := by rw [hfl] at hf; simpa using hf
    have hc : ctl0 x = .query ![x kR, wd w p.dom, wd w p.tau]
        (fun v => s12 x (v.val % p.B) (lookupCmd (some (x kR)))) := by
      rw [hc0]; simp [lookCtl, hx, hft]
    have hst : (gM P dn Cm Sm ctl0).step x = .query ![x kR, wd w p.dom, wd w p.tau]
        (fun v => setCnt (s12 x (v.val % p.B) (lookupCmd (some (x kR)))) (cnt x)) := by
      rw [gstep x hPx, hc]; simp [guardOp, fixS, h12]
    rw [run_succ_query _ _ _ _ _ hst, lawU, if_neg (by simp), PMF.pure_bind]
    have := hrun (ukey p O (x kR))
    rw [hf] at this
    simp only [Bool.false_eq_true, if_false] at this
    exact this
end phases3
theorem post_lo (c : CallS w) (y : Regs w 990) (ri : Regs w 960) (k : ℕ) (j : ℕ)
    (hc : c.ret = fun r => setPc r j) (i : Fin (990 + 3)) (hi : i.val < 963) :
    post c y ri k i = ri ⟨i.val, hi⟩ := by
  unfold post; rw [hc]; dsimp only; unfold setPc
  rw [Function.update_of_ne (by intro e; subst e; simp [pcR] at hi), setCnt_lo _ _ _ hi,
    ext_lo _ _ _ hi]
theorem post_hi (c : CallS w) (y : Regs w 990) (ri : Regs w 960) (k : ℕ) (j : ℕ)
    (hc : c.ret = fun r => setPc r j) (i : Fin (990 + 3)) (hi : 965 ≤ i.val) (hpc : i ≠ pcR) :
    post c y ri k i = y i := by
  unfold post; rw [hc]; exact ctlReg_post _ _ _ _ i hi hpc
theorem answer_finC (p : LkP w) (x : Regs w 990) (rC : Regs w 960) (k : ℕ) :
    answer (finC p x rC k) = ansL (if x pFR = wd w 1 then some (x pVR) else none)
      (if x 0 = wd w 1 then some (x 1) else none) (answer rC) := by
  set z := post (combC p) (setCnt (s14 x) (cnt x)) rC k with hz
  have zr : ∀ i : Fin (990 + 3), 965 ≤ i.val → i ≠ pcR → z i = (rec13 x) i := fun i hi hpc => by
    rw [hz, post_hi _ _ _ _ 15 rfl i hi hpc, setCnt_hi _ _ _ hi]
    unfold s14 setPc win
    rw [Function.update_of_ne hpc, ext_hi _ _ _ (by omega)]
  have z0 : z 0 = rC 0 := by rw [hz, post_lo _ _ _ _ 15 rfl 0 (by decide)]; rfl
  have z1 : z 1 = rC 1 := by rw [hz, post_lo _ _ _ _ 15 rfl 1 (by decide)]; rfl
  have zpF : z pFR = x pFR := by
    rw [zr pFR (by simp [pFR]) (by decide)]; unfold rec13; simp [Function.update_apply, pFR, bFR, bVR]
  have zpV : z pVR = x pVR := by
    rw [zr pVR (by simp [pVR]) (by decide)]; unfold rec13; simp [Function.update_apply, pVR, bFR, bVR]
  have zbF : z bFR = x 0 := by
    rw [zr bFR (by simp [bFR]) (by decide)]; unfold rec13; simp [Function.update_apply, bFR, bVR]
  have zbV : z bVR = x 1 := by
    rw [zr bVR (by simp [bVR]) (by decide)]; unfold rec13; simp [Function.update_apply, bVR]
  have f0 : finC p x rC k 0 = ans0 z := by
    unfold finC; rw [setCnt_lo _ _ _ (by decide), ← hz]; unfold fin setPc
    simp [Function.update_apply, pcR]
  have f1 : finC p x rC k 1 = ans1 z := by
    unfold finC; rw [setCnt_lo _ _ _ (by decide), ← hz]; unfold fin setPc
    simp [Function.update_apply, pcR]
  unfold answer
  rw [f0, f1]
  unfold ans0 ans1
  rw [zpF, zpV, zbF, zbV, z0, z1]
  by_cases h1 : x pFR = wd w 1
  · simp only [wd] at h1 ⊢; simp [h1, ansL]
  · by_cases h2 : x 0 = wd w 1
    · simp only [wd] at h1 h2 ⊢; simp [h1, h2, ansL]
    · simp only [wd] at h1 h2 ⊢; simp [h1, h2, ansL]
theorem finC_state (hw : 16 ≤ w) (p : LkP w) (x : Regs w 990) (rC : Regs w 960) (k : ℕ) :
    pcv (finC p x rC k) = 0 ∧ cnt (finC p x rC k) = 0 ∧ dn (finC p x rC k) = true := by
  unfold finC
  refine ⟨?_, cnt_setCnt _ _ (Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w)), ?_⟩
  · rw [pcv_setCnt]; exact pcv_setPc hw _ (by norm_num)
  · rw [dn_setCnt, dn_fin hw]
theorem x13_reg (p : LkP w) (x : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) (rB : Regs w 960)
    (k : ℕ) : x13 p x u cmd rB k pFR = x 0 ∧ x13 p x u cmd rB k pVR = x 1 ∧
      x13 p x u cmd rB k 0 = rB 0 ∧ x13 p x u cmd rB k 1 = rB 1 := by
  unfold x13
  refine ⟨?_, ?_, post_lo _ _ _ _ 13 rfl 0 (by decide), post_lo _ _ _ _ 13 rfl 1 (by decide)⟩
  · rw [post_hi _ _ _ _ 13 rfl pFR (by simp [pFR]) (by decide), setCnt_hi _ _ _ (by simp [pFR])]
    unfold s12 setPc win rec11
    simp [Function.update_apply, pFR, pcR, uR, pVR, ext]
  · rw [post_hi _ _ _ _ 13 rfl pVR (by simp [pVR]) (by decide), setCnt_hi _ _ _ (by simp [pVR])]
    unfold s12 setPc win rec11
    simp [Function.update_apply, pFR, pcR, uR, pVR, ext]
theorem pileCmd_eq (k c : Word w) :
    pileCmd k c = (if decide (c = Word.zero w) then lookupCmd none
      else ![Word.ofNat w 1, k, if c = wd w 2 then wd w 2 else wd w 1]) := by
  unfold pileCmd
  by_cases h1 : c = Word.zero w
  · simp [h1]
  · simp only [h1, if_false, decide_false, Bool.false_eq_true]
    by_cases h2 : c = wd w 2
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2]; rfl
theorem rd_s1 (s : Regs w 990) (k : ℕ) :
    rd h960 (setCnt (s1 s) k) = setIn (fun _ => Word.zero w) (pileCmd (s 1) (s 2)) := by
  rw [rd_setCnt]
  unfold s1 setPc
  rw [rd_update_hi _ _ (by simp [pcR]), rd_update_hi _ _ (by simp [cR]),
    rd_update_hi _ _ (by simp [kR]), win, rd_ext']
theorem s1_reg (s : Regs w 990) : s1 s kR = s 1 ∧ s1 s cR = s 2 := by
  unfold s1 setPc
  constructor <;> simp [Function.update_apply, kR, cR, pcR]
def x11 (p : LkP w) (s : Regs w 990) (rP : Regs w 960) (k : ℕ) : Regs w 990 :=
  post (pileC p) (setCnt (s1 s) (cnt s)) rP k
theorem x11_reg (p : LkP w) (s : Regs w 990) (rP : Regs w 960) (k : ℕ) :
    x11 p s rP k cR = s 2 ∧ x11 p s rP k kR = s 1 ∧ x11 p s rP k 0 = rP 0 ∧
      x11 p s rP k 1 = rP 1 := by
  obtain ⟨e1, e2⟩ := s1_reg s
  unfold x11
  refine ⟨?_, ?_, post_lo _ _ _ _ 11 rfl 0 (by decide), post_lo _ _ _ _ 11 rfl 1 (by decide)⟩
  · rw [post_hi _ _ _ _ 11 rfl cR (by simp [cR]) (by decide), setCnt_hi _ _ _ (by simp [cR]), e2]
  · rw [post_hi _ _ _ _ 11 rfl kR (by simp [kR]) (by decide), setCnt_hi _ _ _ (by simp [kR]), e1]
theorem answer_isSome_iff (r : Regs w 960) : (answer r).isSome = true ↔ r 0 = wd w 1 := by
  unfold answer; split_ifs with h <;> simp [h, wd]
section phases4
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nP jP m₁P fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodP : Oracle w → (Fin nP → Elem w) → Prop}
  {StP : Oracle w → (Fin nP → Elem w) → Finset (Fin nP)} {tbP teP : Trace}
  {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [Fintype Λ₁] [Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodC : Oracle w → (Fin nC → Elem w) → Prop}
  {StC : Oracle w → (Fin nC → Elem w) → Finset (Fin nC)} {tbC teC : Trace}
  {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
include h
theorem lookup_run (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (s : Regs w 990) (mem : Mem w) (hs0 : pcv s = 0) (hsd : dn s = false) (hs1 : s 0 = wd w 1)
    (XP : Fin nP → Elem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (X : Fin p.B → Fin nB → Elem w) (XC : Fin nC → Elem w)
    (hRP : RepP O XP (fun _ => Word.zero w) (view p.bP p.SpP mem))
    (hRB : ∀ u : Fin p.B, RepB O (ℓ u) (X u) (fun _ => Word.zero w)
      (view (p.bB + u * p.SpB) p.SpB mem))
    (hRC : RepC O XC (fun _ => Word.zero w) (view p.bC p.SpC mem))
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, cnt s + (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl) :
    let flP := decide (s 2 = Word.zero w)
    let aP := if flP then none else idealAnswer XP (some (s 1))
    let fl := decide (s 2 = Word.zero w ∨ s 2 = wd w 2 ∨ aP.isSome = true)
    ∃ (GP : Fin (2 ^ jP) × Fin (2 ^ jP) → Regs w 960 × Mem w)
      (GB : Fin (2 ^ jP) × Fin (2 ^ jP) → Fin p.B → Bins jB → Regs w 960 × Mem w)
      (GC : Fin (2 ^ jP) × Fin (2 ^ jP) → Fin p.B → Bins jB → Fin (2 ^ jC) × Fin (2 ^ jC) →
        Regs w 960 × Mem w)
      (F : Fin (2 ^ jP) × Fin (2 ^ jP) → Fin p.B → Bins jB → Fin (2 ^ jC) × Fin (2 ^ jC) →
        Regs w 990),
      (∀ a, answer (GP a).1 = aP ∧
        RepP O (if flP then XP else unvisited XP [some (s 1)]) (fun _ => Word.zero w) (GP a).2 ∧
        view p.bP p.SpP (merge p.bP p.SpP mem (GP a).2) = (GP a).2) ∧
      (∀ a u b, answer (GB a u b).1 = (if fl then none else idealAnswer (X u) (some (s 1))) ∧
        RepB O (ℓ u) (if fl then X u else unvisited (X u) [some (s 1)])
          (fun _ => Word.zero w) (GB a u b).2 ∧
        view (p.bB + u * p.SpB) p.SpB (merge (p.bB + u * p.SpB) p.SpB
          (merge p.bP p.SpP mem (GP a).2) (GB a u b).2) = (GB a u b).2) ∧
      (∀ a u b c, answer (GC a u b c).1 = (if fl then none else idealAnswer XC (some (s 1))) ∧
        RepC O (if fl then XC else unvisited XC [some (s 1)]) (GC a u b c).1 (GC a u b c).2 ∧
        view p.bC p.SpC (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB
          (merge p.bP p.SpP mem (GP a).2) (GB a u b).2) (GC a u b c).2) = (GC a u b c).2) ∧
      (∀ a u b c, pcv (F a u b c) = 0 ∧ cnt (F a u b c) = 0 ∧ dn (F a u b c) = true ∧
        answer (F a u b c) = ansL (answer (GP a).1) (answer (GB a u b).1) (answer (GC a u b c).1)) ∧
      (gM P dn Cm Sm ctl0).run O (1 + (fP + 1 + (1 + (fB + 1 + (1 + (fC + 1 + 2)))))) s mem =
        (lawU flP (HP O (s 1))).bind fun a =>
        (lawU fl (ukey p O (s 1))).bind fun u =>
        (lawU fl (HB O (s 1))).bind fun b =>
        (lawU fl (HC O (s 1))).bind fun c =>
          PMF.pure (some (F a u b c,
            merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB
              (merge p.bP p.SpP mem (GP a).2) (GB a u b).2) (GC a u b c).2,
            relT p.bP (LTP a) ++ (relT (p.bB + u * p.SpB) (LTB b) ++ relT p.bC (LTC c)))) := by
  intro flP aP fl
  have hw := h.hw
  have hPs : P s = none := by rw [h.pSel s (Or.inl hs0) (fun h12 => by omega)]; simp [lookP, hs0]
  have hc : ctl0 s = .sample 1 Nat.one_pos (fun _ => s1 s) := by
    rw [h.ctl s (Or.inr (Or.inr (Or.inr ⟨hs0, hsd, hs1⟩)))]; simp [lookCtl, hs0]
  have h10 : pcv (s1 s) = 10 := pcv_setPc hw _ (by norm_num)
  have hD : dn (s1 s) = false := by simp [dn, h10]
  rw [run_enter O _ s mem (s1 s) hPs hc hD]
  set y := setCnt (s1 s) (cnt s) with hy_def
  have hpy : pcv y = 10 := by rw [hy_def, pcv_setCnt, h10]
  have hPy : P y = some (pileC p) := by rw [h.pSel y (Or.inr (by omega)) (fun h12 => by omega)]; simp [lookP, hpy]
  have hcy : cnt y = cnt s := cnt_setCnt _ _ (cnt_lt s)
  have hcmd := rd_s1 s (cnt s)
  rw [pileCmd_eq] at hcmd
  have hcw : (if s 2 = wd w 2 then wd w 2 else wd w 1) = Word.ofNat w 1 ∨
      (if s 2 = wd w 2 then wd w 2 else wd w 1) = Word.ofNat w 2 := by
    split_ifs
    · right; rfl
    · left; rfl
  have hBC : p.bB + p.B * p.SpB ≤ p.bC := by have := hlay.1; have := hlay.2; omega
  have hK : ∀ (r' : Regs w 960) (a : Fin (2 ^ jP) × Fin (2 ^ jP)) (m' : Mem w), _ := fun r' a m' =>
    phB (Cm := Cm) (Sm := Sm) O h SB SC hB0 (x11 p s r' (LTP a).length)
      (merge p.bP p.SpP mem m') (pcv_setPc hw _ (by norm_num)) ℓ X XC
      (fun u => by
        have hu : (u.val + 1) * p.SpB ≤ p.B * p.SpB := Nat.mul_le_mul_right _ u.isLt
        rw [Nat.add_mul, one_mul] at hu
        rw [view_merge_disj _ _ _ _ (Or.inl (by have := hlay.1; omega))]; exact hRB u)
      (by
        rw [view_merge_disj _ _ _ _ (Or.inr hlay.2)]; exact hRC)
      hBC haB haC (fun b c => by
        have hk : cnt y + (LTP a).length < 2 ^ w * 2 ^ w := lt_of_le_of_lt (by
          rw [hcy]; have := hb a b c; omega) h.clw
        unfold x11; unfold post pileC; dsimp only
        rw [← hy_def, cnt_post_ret _ _ _ _ hk, hcy]; have := hb a b c; omega)
  choose GBf GCf hGBf hGCf hrunf using hK
  obtain ⟨GP, hGP, hrunP⟩ := callX O (pileC p) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) SP
    h.ctlDep h.clw _ y mem hPy flP (s 1) _ hcw hcmd XP hRP haP
    (fun a => by
      show cnt y + (LTP a).length ≤ p.Cl
      rw [hcy]; have := hb a (Classical.arbitrary _) (Classical.arbitrary _); omega)
    (fun a r' m' _ => by
      have := hrunf r' a m'
      simp only [x11, ← hy_def, pileC] at this ⊢
      rw [this]
      simp [PMF.support_bind])
  have hfl : ∀ a, decide (freshT (x11 p s (GP a).1 (LTP a).length cR)
      (x11 p s (GP a).1 (LTP a).length 0)) = fl := by
    intro a
    obtain ⟨e1, -, e3, -⟩ := x11_reg p s (GP a).1 (LTP a).length
    rw [e1, e3]
    unfold freshT
    have := answer_isSome_iff (GP a).1
    rw [(hGP a).1] at this
    simp only [fl, ← this]
    rfl
  have hk1 : ∀ a, x11 p s (GP a).1 (LTP a).length kR = s 1 := fun a =>
    (x11_reg p s (GP a).1 (LTP a).length).2.1
  refine ⟨GP, fun a => GBf (GP a).1 a (GP a).2, fun a => GCf (GP a).1 a (GP a).2,
    fun a u b c => finC p (x13 p (x11 p s (GP a).1 (LTP a).length) u
      (if fl then lookupCmd none else lookupCmd (some (s 1)))
      (GBf (GP a).1 a (GP a).2 u b).1 (LTB b).length) (GCf (GP a).1 a (GP a).2 u b c).1
      (LTC c).length,
    fun a => ⟨(hGP a).1, hP0 _ _ _ (hGP a).2.1, (hGP a).2.2⟩, ?_, ?_, ?_, ?_⟩
  · intro a u b
    have := hGBf (GP a).1 a (GP a).2 u b
    rw [hfl a, hk1 a] at this
    exact this
  · intro a u b c
    have := hGCf (GP a).1 a (GP a).2 u b c
    rw [hfl a, hk1 a] at this
    exact this
  · intro a u b c
    obtain ⟨p1, p2, p3⟩ := finC_state hw p (x13 p (x11 p s (GP a).1 (LTP a).length) u
      (if fl then lookupCmd none else lookupCmd (some (s 1)))
      (GBf (GP a).1 a (GP a).2 u b).1 (LTB b).length) (GCf (GP a).1 a (GP a).2 u b c).1
      (LTC c).length
    refine ⟨p1, p2, p3, ?_⟩
    rw [answer_finC]
    obtain ⟨q1, q2, q3, q4⟩ := x13_reg p (x11 p s (GP a).1 (LTP a).length) u
      (if fl then lookupCmd none else lookupCmd (some (s 1)))
      (GBf (GP a).1 a (GP a).2 u b).1 (LTB b).length
    obtain ⟨-, -, e3, e4⟩ := x11_reg p s (GP a).1 (LTP a).length
    rw [q1, q2, q3, q4, e3, e4]
    rfl
  · rw [hrunP]
    congr 1
    funext a
    have := hrunf (GP a).1 a (GP a).2
    rw [hfl a, hk1 a] at this
    simp only [x11, ← hy_def, pileC] at this ⊢
    rw [this]
    simp only [PMF.map_bind, PMF.pure_map, Machine.appendOut, Option.map_some]
end phases4
theorem bins_disj (p : LkP w) (hlay : p.bB + p.B * p.SpB ≤ p.bC) (u v : Fin p.B) (h : u ≠ v) :
    p.bB + u * p.SpB + p.SpB ≤ p.bB + v * p.SpB ∨ p.bB + v * p.SpB + p.SpB ≤ p.bB + u * p.SpB := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h1 | h1
  · left
    have : (u.val + 1) * p.SpB ≤ v.val * p.SpB := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at this; omega
  · right
    have : (v.val + 1) * p.SpB ≤ u.val * p.SpB := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, one_mul] at this; omega
theorem bin_lt (p : LkP w) (hlay : p.bB + p.B * p.SpB ≤ p.bC) (u : Fin p.B) :
    p.bB + u * p.SpB + p.SpB ≤ p.bC := by
  have : (u.val + 1) * p.SpB ≤ p.B * p.SpB := Nat.mul_le_mul_right _ u.isLt
  rw [Nat.add_mul, one_mul] at this; omega
theorem lkInv_after (p : LkP w) {nP nB LB nC : ℕ}
    {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
    {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
    {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop} (O : Oracle w)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (X : Fin p.B → Fin nB → Elem w)
    (mem : Mem w) (hRB : ∀ u : Fin p.B, RepB O (ℓ u) (X u) (fun _ => Word.zero w)
      (view (p.bB + u * p.SpB) p.SpB mem))
    (XP' : Fin nP → Elem w) (Xu' : Fin nB → Elem w) (XC' : Fin nC → Elem w) (u : Fin p.B)
    (mP mB : Mem w) (rC : Regs w 960) (mC : Mem w)
    (hP : RepP O XP' (fun _ => Word.zero w) mP ∧ view p.bP p.SpP (merge p.bP p.SpP mem mP) = mP)
    (hB : RepB O (ℓ u) Xu' (fun _ => Word.zero w) mB ∧ view (p.bB + u * p.SpB) p.SpB
      (merge (p.bB + u * p.SpB) p.SpB (merge p.bP p.SpP mem mP) mB) = mB)
    (hC : RepC O XC' rC mC ∧ view p.bC p.SpC (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB
      (merge p.bP p.SpP mem mP) mB) mC) = mC) :
    LkInv p RepP RepB RepC O XP' ℓ (Function.update X u Xu') XC'
      (merge p.bC p.SpC (merge (p.bB + u * p.SpB) p.SpB (merge p.bP p.SpP mem mP) mB) mC) := by
  obtain ⟨h1, h2⟩ := hlay
  have h2' : p.bB + p.B * p.SpB ≤ p.bC := by omega
  have hbu : ∀ v : Fin p.B, p.bB + v * p.SpB + p.SpB ≤ p.bP := fun v => by
    have hv : (v.val + 1) * p.SpB ≤ p.B * p.SpB := Nat.mul_le_mul_right _ v.isLt
    rw [Nat.add_mul, one_mul] at hv; omega
  refine ⟨?_, fun v => ?_, ?_⟩
  · rw [view_merge_disj _ _ _ _ (Or.inl h2),
      view_merge_disj _ _ _ _ (Or.inr (hbu u)), hP.2]
    exact hP.1
  · have hv := bin_lt p h2' v
    rw [view_merge_disj _ _ _ _ (Or.inl hv)]
    by_cases huv : v = u
    · subst huv; rw [hB.2, Function.update_self]; exact hB.1
    · rw [view_merge_disj _ _ _ _ (bins_disj p h2' v u huv),
        view_merge_disj _ _ _ _ (Or.inl (hbu v)),
        Function.update_of_ne huv]
      exact hRB v
  · rw [hC.2]; exact hC0 _ _ _ hC.1
theorem lookupCmdX_eq {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (q : Option (Word w)) : lookupCmdX S₁ S₂ q = ![wd w 1, cmdK q, cmdC S₁ S₂ q] := by
  cases q with
  | none => rfl
  | some k =>
    simp only [lookupCmdX, cmdC, cmdK]
    split_ifs <;> rfl
theorem start_state (hw : 16 ≤ w) {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (q : Option (Word w)) (r : Regs w 990) (hr : pcv r = 0) :
    let s := setIn r (lookupCmdX S₁ S₂ q)
    pcv s = 0 ∧ dn s = false ∧ s 0 = wd w 1 ∧ s 1 = cmdK q ∧ s 2 = cmdC S₁ S₂ q ∧ cnt s = cnt r ∧
      (s 2 = Word.zero w ↔ q = none) ∧
      (∀ k, q = some k → (s 2 = wd w 2 ↔ (findKey S₁ k).isSome = true)) := by
  intro s
  have e : ∀ i : Fin (990 + 3), 3 ≤ i.val → s i = r i := fun i hi => by
    simp only [s, setIn]; rw [dif_neg (by omega)]
  have s0 : s 0 = wd w 1 := by simp only [s, setIn, lookupCmdX_eq]; rfl
  have s1' : s 1 = cmdK q := by simp only [s, setIn, lookupCmdX_eq]; rfl
  have s2 : s 2 = cmdC S₁ S₂ q := by simp only [s, setIn, lookupCmdX_eq]; rfl
  have hp : pcv s = 0 := by unfold pcv; rw [e pcR (by simp [pcR])]; exact hr
  have n4 : ∀ c : ℕ, c < 4 → wd w c ≠ wd w 4 := fun c hc => wd_ne hw (by omega) (by norm_num)
    (by omega)
  have z4 : Word.zero w ≠ wd w 4 := by rw [← wd_zero']; exact n4 0 (by norm_num)
  have c4 : cmdC S₁ S₂ q ≠ wd w 4 := by
    cases q with
    | none => exact z4
    | some k =>
      simp only [cmdC]
      split_ifs
      · exact n4 2 (by norm_num)
      · exact n4 3 (by norm_num)
      · exact n4 1 (by norm_num)
  refine ⟨hp, ?_, s0, s1', s2, ?_, ?_, ?_⟩
  · simp [dn, hp, s2, c4]
  · unfold cnt; rw [e iHi (by simp [iHi]), e iLo (by simp [iLo])]
  · rw [s2]
    cases q with
    | none => simp [cmdC]
    | some k =>
      simp only [cmdC, reduceCtorEq, iff_false]
      rw [← wd_zero']
      split_ifs
      · exact wd_ne (a := 2) (b := 0) hw (by norm_num) (by norm_num) (by norm_num)
      · exact wd_ne (a := 3) (b := 0) hw (by norm_num) (by norm_num) (by norm_num)
      · exact wd_ne (a := 1) (b := 0) hw (by norm_num) (by norm_num) (by norm_num)
  · intro k hk
    subst hk
    rw [s2]
    simp only [cmdC]
    split_ifs with h1 h2
    · simp [h1]
    · simp only [h1, Bool.false_eq_true, iff_false]
      exact wd_ne (a := 3) (b := 2) hw (by norm_num) (by norm_num) (by norm_num)
    · simp only [h1, Bool.false_eq_true, iff_false]
      exact wd_ne (a := 1) (b := 2) hw (by norm_num) (by norm_num) (by norm_num)
end CombX.Look
end
section
set_option autoImplicit false
namespace CombX.RouteA
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look
variable {w : ℕ}
theorem setT_setCnt (r0 : Regs w 990) (pc q pc' q' : ℕ) (f k b c f' k' b' c' : Word w) (cn : ℕ) :
    setT (aS r0 pc q f k b c cn) pc' q' f' k' b' c' = aS r0 pc' q' f' k' b' c' cn := by
  funext i
  unfold aS setT setCnt
  simp only [Function.update_apply]
  by_cases h1 : i = iHi
  · subst h1; simp [pcR, iR, tF, tK, tB, tC, iHi]
  · by_cases h2 : i = iLo
    · subst h2; simp [pcR, iR, tF, tK, tB, tC, iLo]
    · simp only [h1, h2, if_false]
      split_ifs <;> first | rfl | simp_all
theorem aS_get (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ) :
    aS r0 pc q f k b c cn pcR = wd w pc ∧ aS r0 pc q f k b c cn iR = wd w q ∧
    aS r0 pc q f k b c cn tF = f ∧ aS r0 pc q f k b c cn tK = k ∧
    aS r0 pc q f k b c cn tB = b ∧ aS r0 pc q f k b c cn tC = c := by
  have hh : ∀ i : Fin (990 + 3), 965 ≤ i.val → aS r0 pc q f k b c cn i = setT r0 pc q f k b c i :=
    fun i hi => setCnt_hi _ _ i hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hh _ (by simp [pcR, iR, tF, tK, tB, tC])]; simp [setT, pcR, iR, tF, tK, tB, tC])
theorem aS_cnt (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ)
    (hcn : cn < 2 ^ w * 2 ^ w) : cnt (aS r0 pc q f k b c cn) = cn := cnt_setCnt _ _ hcn
theorem aS_pcv (hw : 16 ≤ w) (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ)
    (hpc : pc < 65536) : pcv (aS r0 pc q f k b c cn) = pc := by
  unfold pcv; rw [(aS_get r0 pc q f k b c cn).1]; exact wd_val hw hpc
section steps
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (hw : 16 ≤ w)
  (hD : ∀ s, pcv s ≠ 0 → D s = false)
include hw hD
theorem fixS_aS (r0 : Regs w 990) (pc q' : ℕ) (f k b c : Word w) (cn cn' : ℕ) (hpc : pc < 65536)
    (hpc0 : pc ≠ 0) :
    fixS D (aS r0 pc q' f k b c cn) cn' = aS r0 pc q' f k b c cn' := by
  unfold fixS
  rw [hD _ (by rw [aS_pcv hw _ _ _ _ _ _ _ _ hpc]; exact hpc0), if_neg (by simp)]
  unfold aS; rw [setCnt_setCnt]
variable (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ) (mem : Mem w)
  (pc' q' : ℕ) (hpc' : pc' < 65536) (hpc0 : pc' ≠ 0)
  (hP : P (aS r0 pc q f k b c cn) = none) (hcw : cn + 1 < 2 ^ w * 2 ^ w)
include hpc' hpc0 hP hcw
theorem stepS (f' k' b' c' : Word w)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => setT (aS r0 pc q f k b c cn) pc' q' f' k' b' c')) :
    DetExec (gM P D Cm Sm ctl0) O (aS r0 pc q f k b c cn) mem
      (aS r0 pc' q' f' k' b' c' cn) mem [] 1 := by
  have h := det_skip (D := D) (Cm := Cm) (Sm := Sm) O _ mem _ hP hc
  rwa [setT_setCnt, aS_cnt _ _ _ _ _ _ _ _ (by omega), fixS_aS hw hD _ _ _ _ _ _ _ _ _ hpc' hpc0]
    at h
end steps
end CombX.RouteA
end
section
set_option autoImplicit false
namespace CombX.Loop
open OblivRAM OblivRAMLib OblivRAMLib.Machine
variable {w K : ℕ}
theorem loopLaw_length {α : Type} (κ : List α → PMF α) (τ : List α → α → Trace) :
    ∀ k h p, p ∈ (loopLaw κ τ k h).support → p.1.length = h.length + k := by
  intro k
  induction k with
  | zero => intro h p hp; simp [loopLaw] at hp; subst hp; rfl
  | succ k ih =>
    intro h p hp
    simp only [loopLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hp
    obtain ⟨x, -, q, hq, rfl⟩ := hp
    rw [ih _ _ hq]; simp; omega
end CombX.Loop
end
section
set_option autoImplicit false
namespace CombX.Samp
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.Mult CombX.Loop
variable {w : ℕ}
theorem memL_frame (q : RS) (mem : Mem w) (h : List ℕ) (a : ℕ)
    (ha : a < q.LA ∨ q.LA + h.length ≤ a) : memL q mem h a = mem a := by
  unfold memL; rw [if_neg (by omega)]
theorem bcs {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
theorem seqL_len : ∀ (B N : ℕ) (t : List ℕ), t ∈ (seqL B N).support → t.length = B := by
  intro B
  induction B with
  | zero => intro N t ht; simp [seqL] at ht; simp [ht]
  | succ B ih =>
    intro N t ht
    simp only [seqL, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at ht
    obtain ⟨l, -, t', ht', rfl⟩ := ht
    simp [ih _ _ ht']
end CombX.Samp
end
section
set_option autoImplicit false
namespace CombX.RouteC
open OblivRAM OblivRAMLib CombX.RouteA CombX.RouteB
variable {w : ℕ}
section content
variable (q : RB) (m : Mem w)
  (hst : 3 * q.μ ≤ q.st) (hl1 : q.binA + q.st * q.B ≤ q.scr) (hl2 : q.scr + 3 ≤ q.ovA)
  (hβB : ∀ p < q.n, bv q m p < q.B)
theorem wrW_apply (p i : ℕ) (mm : Mem w) (a : ℕ) :
    wrW q m p i mm a =
      if a = q.ovA + 3 * p + i then (if keep q m p then Word.zero w else m (3 * p + i))
      else if a = bAd q (bv q m p) (rv q m p) + i then
        (if keep q m p then m (3 * p + i) else Word.zero w)
      else mm a := by
  unfold wrW; simp only [Function.update_apply]
include hst hl1 hl2 hβB
omit hst hl1 hl2 hβB in
theorem mB_stable (a p : ℕ) :
    ∀ P, p ≤ P → (∀ p', p ≤ p' → p' < P → ∀ i < 3,
      a ≠ q.ovA + 3 * p' + i ∧ a ≠ bAd q (bv q m p') (rv q m p') + i) →
      mB q m P a = mB q m p a := by
  intro P
  induction P with
  | zero => intro hp _; rw [Nat.le_zero.mp hp]
  | succ P ih =>
    intro hp hno
    by_cases hpP : p = P + 1
    · rw [hpP]
    have h0 := hno P (by omega) (by omega) 0 (by norm_num)
    have h1 := hno P (by omega) (by omega) 1 (by norm_num)
    have h2 := hno P (by omega) (by omega) 2 (by norm_num)
    simp only [mB]
    rw [wrW_apply, if_neg h2.1, if_neg h2.2, wrW_apply, if_neg h1.1, if_neg h1.2, wrW_apply,
      if_neg h0.1, if_neg h0.2]
    exact ih (by omega) fun p' h1 h2 i hi => hno p' h1 (by omega) i hi
variable (hinj : ∀ p p', p < q.n → p' < q.n → bv q m p = bv q m p' → rv q m p = rv q m p' → p = p')
include hinj
end content
end CombX.RouteC
end
section
set_option autoImplicit false
namespace CombX.RouteAll
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.RouteB CombX.RouteC CombX.Samp CombX.Mult
variable {w : ℕ}
section mem
variable (q : RL) (β : ℕ → ℕ) (mem0 : Mem w) (t : List ℕ)
  (hnw : q.n < 2 ^ w) (hβ : ∀ p, β p < q.B) (hBw : q.B < 2 ^ w)
include hnw hβ hBw
theorem bv_eq (p : ℕ) (hp : p < q.n) : bv q.qB (mR q β mem0 t) p = β p := by
  unfold bv mR
  rw [memL_frame _ _ _ _ (Or.inl (by simp [RL.qB, RL.qS, RL.βA, RL.LA]; omega))]
  unfold mA
  rw [if_pos (by simp [RL.qB, RL.qA]; omega)]
  simp only [RL.qB, RL.qA, Nat.add_sub_cancel_left]
  exact Nat.mod_eq_of_lt (by have := hβ p; omega)
end mem
end CombX.RouteAll
end
section
set_option autoImplicit false
namespace CombX.Place
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
theorem placeC_arity {c0 : Circuit (Word w)} {K : ℕ} (h : c0.MaxArity K) (hK : 1 ≤ K) (s n : ℕ) :
    (placeC c0 s n).MaxArity K := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact renC_arity h _ _ g hg
  · exact (fillC_arity _ _ _ g hg).trans hK
theorem placeC_sample {c0 : Circuit (Word w)} {M : ℕ} (h : c0.MaxSample M) (hM : 1 ≤ M) (s n : ℕ) :
    (placeC c0 s n).MaxSample M := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact renC_sample h _ _ g hg
  · rw [fillC_det _ _ _ g hg]; exact hM
theorem placeC_addr (c0 : Circuit (Word w)) (s n : ℕ) :
    ∀ g ∈ placeC c0 s n, ∀ i, g.addr i < s * n + c0.cost := by
  intro g hg i
  rcases List.mem_append.mp hg with hg | hg
  · exact cmpC_addr_lt c0 (s * n) g hg i
  · exact (fillC_addr _ _ _ g hg i).2
def tapeOf (c0 : Circuit (Word w)) (s n : ℕ) (t : (placeC c0 s n).Tape) : c0.Tape :=
  tapeRen _ _ c0 (tapeAppend (cmpC c0 (s * n)) (fillC (s * n) c0.cost (Word.zero w)) t).1
theorem place_run (c0 : Circuit (Word w)) (s n : ℕ) (hs : 0 < s) (t : (placeC c0 s n).Tape)
    (mem : ℕ → Word w) (hz : ∀ a, s * n ≤ a → a < s * n + c0.cost → mem a = Word.zero w) :
    (placeC c0 s n).run t mem =
      writeRecs mem 0 (OptShuffle.output c0 (tapeOf c0 s n t) (readRecs w s n 0 mem)) := by
  rw [run_append, run_fillC]
  funext a
  unfold writeRecs
  by_cases hf : s * n ≤ a ∧ a < s * n + c0.cost
  · rw [if_pos hf, dif_neg (by omega), hz a hf.1 hf.2]
  · rw [if_neg hf]
    by_cases hb : a < s * n
    · rw [cmpC_spec c0 (s * n) (Word.zero w) _ _ hz a hb, dif_pos (by omega)]
      have hv : (fun b => if b < s * n then mem b else Word.zero w) =
          loadRecs (readRecs w s n 0 mem) := by
        have := readRecs_view_load (S := 0) (n := n) hs mem
        simp only [Nat.add_zero] at this
        exact this
      rw [hv]
      unfold OptShuffle.output readRecs tapeOf
      congr 1
      have := Nat.div_add_mod a s
      simp only [Nat.sub_zero, Nat.zero_add]; omega
    · rw [cmpC_frame c0 (s * n) _ _ a (by omega), dif_neg (by omega)]
theorem place_law (c0 : Circuit (Word w)) (s n : ℕ) (hs : 0 < s) (mem : ℕ → Word w)
    (hz : ∀ a, s * n ≤ a → a < s * n + c0.cost → mem a = Word.zero w) :
    (PMF.uniformOfFintype (placeC c0 s n).Tape).map (fun t => (placeC c0 s n).run t mem) =
      (PMF.uniformOfFintype c0.Tape).map
        (fun u => writeRecs mem 0 (OptShuffle.output c0 u (readRecs w s n 0 mem))) := by
  simp_rw [place_run c0 s n hs _ mem hz]
  let φ : (placeC c0 s n).Tape ≃ c0.Tape × (fillC (s * n) c0.cost (Word.zero w)).Tape :=
    (tapeAppend _ _).trans ((tapeRen _ _ c0).prodCongr (Equiv.refl _))
  have : (fun t : (placeC c0 s n).Tape =>
      writeRecs mem 0 (OptShuffle.output c0 (tapeOf c0 s n t) (readRecs w s n 0 mem))) =
      ((fun u => writeRecs mem 0 (OptShuffle.output c0 u (readRecs w s n 0 mem))) ∘ Prod.fst) ∘ φ :=
    rfl
  rw [this, map_uniform_equiv, ← PMF.map_comp, uniform_map_fst]
end CombX.Place
end
section
namespace PerfORAM
open OblivRAM OblivRAMLib
variable {w K : ℕ}
def prependOut (t : Trace) : Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, x.2.1, t ++ x.2.2)
theorem prependOut_nil : (prependOut (w := w) (K := K) []) = id := by
  funext x; cases x <;> simp [prependOut]
theorem prependOut_append (t1 t2 : Trace) :
    (prependOut (w := w) (K := K) t1) ∘ prependOut t2 = prependOut (t1 ++ t2) := by
  funext x; cases x <;> simp [prependOut]
theorem _root_.OblivRAMLib.DetExec.run_prefix {M : Machine w K} {O : Oracle w} {r m r' m' t k}
    (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (k + f) r m = (M.run O f r' m').map (prependOut t) := by
  induction h with
  | refl r m => intro f; simp [prependOut_nil, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f, PMF.map_comp]
    congr 1; funext x; cases x <;> simp [prependOut]
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show k + 1 + f = (k + f) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]
end PerfORAM
end
section
set_option autoImplicit false
namespace SmallX.EmbedR960
open OblivRAM OblivRAMLib PerfORAM
variable {w : ℕ}
theorem circTrace_length (c : Circ w) : (circTrace c).length = 2 * OblivCircuit.Circuit.cost c := by
  induction c with
  | nil => simp [circTrace, OblivCircuit.Circuit.cost]
  | cons g c ih =>
    simp only [circTrace, List.flatMap_cons, List.length_append] at ih ⊢
    rw [ih]; simp [gateTrace, OblivCircuit.Circuit.cost]; ring
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem vReg_val {j : ℕ} (hj : j < 960) : (vReg j).val = 3 + j := by
  simp [vReg, Nat.mod_eq_of_lt (show 3 + j < 963 by omega)]
theorem vReg_scratch {j : ℕ} (hj : j < 512) : Scratch (vReg j) := by
  left; rw [vReg_val (by omega)]; omega
theorem vReg_ne_J {j : ℕ} (hj : j < 512) : vReg j ≠ iJ := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iJ] at this; omega
theorem vReg_ne_R {j : ℕ} (hj : j < 512) : vReg j ≠ iR := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iR] at this; omega
theorem vReg_ne_G {j : ℕ} (hj : j < 512) : vReg j ≠ iG := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iG] at this; omega
theorem vReg_ne_Gh {j : ℕ} (hj : j < 512) : vReg j ≠ iGh := by
  intro h; have := congrArg Fin.val h; rw [vReg_val (by omega)] at this; simp [iGh] at this; omega
theorem vReg_inj {i j : ℕ} (hi : i < 512) (hj : j < 512) (h : vReg i = vReg j) : i = j := by
  have := congrArg Fin.val h; rw [vReg_val (by omega), vReg_val (by omega)] at this; omega
theorem kept_ne_scratch {i j : Fin (960 + 3)} (hi : KeptR i) (hj : Scratch j) : i ≠ j := by
  rintro rfl; exact hi.1 hj
theorem idx_upd (r : Rg w) (i : Fin (960 + 3)) (v : Word w) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    idx (Function.update r i v) = idx r := by
  unfold idx; rw [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2)]
theorem scratch_ne_G {i : Fin (960 + 3)} (h : Scratch i) : i ≠ iG := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iG] at h
  · decide
  · decide
theorem scratch_ne_Gh {i : Fin (960 + 3)} (h : Scratch i) : i ≠ iGh := by
  rcases h with h | rfl | rfl
  · intro e; subst e; simp [iGh] at h
  · decide
  · decide
theorem idx_setIdx (r : Rg w) (n : ℕ) (hn : n < 2 ^ w * 2 ^ w) : idx (setIdx r n) = n := by
  unfold idx setIdx
  rw [Function.update_self, Function.update_of_ne (by decide : iG ≠ iGh), Function.update_self]
  rw [ofNat_val (Nat.mod_lt _ (Nat.two_pow_pos w)), ofNat_val (Nat.div_lt_of_lt_mul hn)]
  exact Nat.div_add_mod' n (2 ^ w)
theorem setIdx_idx (r : Rg w) : setIdx r (idx r) = r := by
  have hlt : (r iG).val < 2 ^ w := (r iG).isLt
  have h1 : idx r % 2 ^ w = (r iG).val := by unfold idx; rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hlt
  have h2 : idx r / 2 ^ w = (r iGh).val := by
    unfold idx; rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hlt, add_zero]
  funext i
  unfold setIdx
  by_cases hi : i = iGh
  · subst hi; rw [Function.update_self, h2]; exact Fin.ext (ofNat_val (r iGh).isLt)
  · rw [Function.update_of_ne hi]
    by_cases hi' : i = iG
    · subst hi'; rw [Function.update_self, h1]; exact Fin.ext (ofNat_val hlt)
    · rw [Function.update_of_ne hi']
theorem setIdx_setIdx (r : Rg w) (a b : ℕ) : setIdx (setIdx r a) b = setIdx r b := by
  funext i; unfold setIdx
  by_cases hi : i = iGh
  · subst hi; simp
  · by_cases hi' : i = iG
    · subst hi'; simp [Function.update_of_ne (by decide : iG ≠ iGh)]
    · simp [Function.update_of_ne hi, Function.update_of_ne hi']
theorem setIdx_kept (r : Rg w) (n : ℕ) (i : Fin (960 + 3)) (h1 : i ≠ iG) (h2 : i ≠ iGh) :
    setIdx r n i = r i := by
  unfold setIdx; rw [Function.update_of_ne h2, Function.update_of_ne h1]
def Clean (r : Rg w) : Prop := ∀ i, Scratch i → r i = Word.zero w
noncomputable def memW (g : G w) (mem : Mem w) (ρ : Fin g.m) : ℕ → Mem w
  | 0 => mem
  | j + 1 => if h : j < g.k then
      Function.update (memW g mem ρ j) (g.addr ⟨j, h⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, h⟩)
    else memW g mem ρ j
theorem memW_apply (g : G w) (mem : Mem w) (ρ : Fin g.m) :
    ∀ j ≤ g.k, ∀ a, memW g mem ρ j a =
      if h : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a then
        g.f (fun i => mem (g.addr i)) ρ (Classical.choose h) else mem a := by
  intro j
  induction j with
  | zero => intro _ a; simp [memW]
  | succ j ih =>
    intro hj a
    simp only [memW, dif_pos (show j < g.k by omega)]
    by_cases ha : g.addr ⟨j, by omega⟩ = a
    · subst ha
      rw [Function.update_self]
      have hex : ∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = g.addr ⟨j, by omega⟩ :=
        ⟨⟨j, by omega⟩, by simp, rfl⟩
      rw [dif_pos hex]
      have := (Classical.choose_spec hex).2
      rw [g.addr_inj this]
    · rw [Function.update_of_ne (Ne.symm ha), ih (by omega) a]
      have hiff : (∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a) ↔
          (∃ i : Fin g.k, (i : ℕ) < j + 1 ∧ g.addr i = a) := by
        constructor
        · rintro ⟨i, hi, h⟩; exact ⟨i, by omega, h⟩
        · rintro ⟨i, hi, h⟩
          refine ⟨i, ?_, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply ha; rw [← h]; congr 1; exact Fin.ext hi.symm
      by_cases hex : ∃ i : Fin g.k, (i : ℕ) < j ∧ g.addr i = a
      · rw [dif_pos hex, dif_pos (hiff.mp hex)]
        congr 1
        exact g.addr_inj ((Classical.choose_spec hex).2.trans (Classical.choose_spec (hiff.mp hex)).2.symm)
      · rw [dif_neg hex, dif_neg (fun h => hex (hiff.mpr h))]
theorem memW_full (g : G w) (mem : Mem w) (ρ : Fin g.m) : memW g mem ρ g.k = g.apply mem ρ := by
  funext a
  rw [memW_apply g mem ρ g.k le_rfl a]
  unfold OblivCircuit.Gate.apply
  have hiff : (∃ i : Fin g.k, (i : ℕ) < g.k ∧ g.addr i = a) ↔ (∃ i, g.addr i = a) :=
    ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, i.isLt, h⟩⟩
  by_cases hex : ∃ i, g.addr i = a
  · rw [dif_pos (hiff.mpr hex), dif_pos hex]
    congr 1
    exact g.addr_inj ((Classical.choose_spec (hiff.mpr hex)).2.trans (Classical.choose_spec hex).symm)
  · rw [dif_neg (fun h => hex (hiff.mp h)), dif_neg hex]
section run
variable (c : Circ w) (M : Machine w 960) (O : Oracle w) (Q : Rg w → Prop)
  (hQ : ∀ r r' : Rg w, (∀ i, KeptR i → r' i = r i) → Q r → Q r')
  (hM : ∀ r, Q r → gateAt c (idx r) ≠ none → M.step r = embedStep c r)
include hQ hM in
theorem gate_run (g : G w) (gi : ℕ) (hg : gateAt c gi = some g) (hk : g.k ≤ 512)
    (hm : g.m ≤ 2 ^ w) (h2k : 2 * g.k + 2 < 2 ^ w) (_hgi : gi + 1 < 2 ^ w * 2 ^ w)
    (r : Rg w) (mem : Mem w) (hQr : Q r) (hC : Clean r) (hG : idx r = gi) :
    ∀ f, M.run O (2 * g.k + 2 + f) r mem =
      (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
        (M.run O f (setIdx r (gi + 1)) (g.apply mem ρ)).map (prependOut (gateTrace g)) := by
  have hJGh : iJ ≠ iGh := by decide
  have hJG : iJ ≠ iG := by decide
  have hRG : iR ≠ iG := by decide
  have hRGh : iR ≠ iGh := by decide
  have hRJ : iR ≠ iJ := by decide
  have hgn : gateAt c gi ≠ none := by rw [hg]; simp
  have hJ0 : (r iJ).val = 0 := by rw [hC iJ (Or.inr (Or.inr rfl))]; rfl
  have hread : ∀ j ≤ g.k, ∃ rj, DetExec M O r mem rj mem
      ((List.range j).map (fun i => (false, addrN g i))) j ∧ idx rj = gi ∧ (rj iJ).val = j ∧
      (∀ i < j, rj (vReg i) = mem (addrN g i)) ∧ (∀ i, i ≠ iJ → (∀ i' < j, i ≠ vReg i') → rj i = r i) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨r, by simpa using DetExec.refl _ _, hG, hJ0, fun i hi => by omega,
        fun _ _ _ => rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV, hKp⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => hKp i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
      have hs : M.step rj = .read (g.addr ⟨j, by omega⟩)
          (fun v => Function.update (Function.update rj (vReg j) v) iJ (Word.ofNat w (j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hj' : (rj iJ).val < g.k := by omega
        simp only [embedStep, hG', hg, dif_pos hj']
        simp only [hJ']
      refine ⟨_, (hex.trans (DetExec.read hs (DetExec.refl _ _))).cast ?_ rfl, ?_, ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ (vReg_ne_G (by omega)) (vReg_ne_Gh (by omega)), hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi
        rw [Function.update_of_ne (vReg_ne_J (by omega))]
        by_cases hij : i = j
        · subst hij; rw [Function.update_self]; simp [addrN, show i < g.k by omega]
        · rw [Function.update_of_ne, hV i (by omega)]
          intro h; exact hij (vReg_inj (by omega) (by omega) h)
      · intro i hi1 hi2
        rw [Function.update_of_ne hi1, Function.update_of_ne (hi2 j (by omega)),
          hKp i hi1 (fun i' hi' => hi2 i' (by omega))]
  obtain ⟨rk, hexk, hGk, hJk, hVk, hKk⟩ := hread g.k le_rfl
  have hQk : Q rk := hQ r rk (fun i hi => hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
    (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))) hQr
  have hsamp : M.step rk = .sample g.m g.m_pos (fun ρ => Function.update (Function.update rk iR
      (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))) := by
    rw [hM rk hQk (by rw [hGk]; exact hgn)]
    simp only [embedStep, hGk, hg, dif_neg (show ¬ (rk iJ).val < g.k by omega), dif_pos hJk]
  intro f
  rw [show 2 * g.k + 2 + f = g.k + ((g.k + 1 + f) + 1) by omega, hexk.run_prefix,
    Machine.run_succ_sample M O _ _ _ hsamp, PMF.map_bind]
  congr 1; funext ρ
  set r0 := Function.update (Function.update rk iR (Word.ofNat w ρ.val)) iJ (Word.ofNat w (g.k + 1))
    with hr0
  have hrho : rhoOf g r0 = ρ := by
    unfold rhoOf
    have : (r0 iR).val = ρ.val := by
      rw [hr0, Function.update_of_ne hRJ, Function.update_self]; exact ofNat_val (lt_of_lt_of_le ρ.isLt hm)
    rw [dif_pos (by rw [this]; exact ρ.isLt)]; exact Fin.ext this
  have hwrite : ∀ j ≤ g.k, ∃ r', DetExec M O r0 mem r' (memW g mem ρ j)
      ((List.range j).map (fun i => (true, addrN g i))) j ∧ idx r' = gi ∧
      (r' iJ).val = g.k + 1 + j ∧ ∀ i, i ≠ iJ → r' i = r0 i := by
    intro j
    induction j with
    | zero => intro _; refine ⟨r0, by simpa [memW] using DetExec.refl _ _, ?_, ?_, fun _ _ => rfl⟩
              · rw [hr0, idx_upd _ _ _ hJG hJGh, idx_upd _ _ _ hRG hRGh, hGk]
              · rw [hr0, Function.update_self]; exact ofNat_val (by omega)
    | succ j ih =>
      intro hj
      obtain ⟨rj, hex, hG', hJ', hV⟩ := ih (by omega)
      have hQj : Q rj := hQ r rj (fun i hi => by
        rw [hV i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
          Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
          hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
            (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
      have hvals : vals rj g.k = fun i => mem (g.addr i) := by
        funext i; simp only [vals]
        rw [hV _ (vReg_ne_J (by omega)), hr0, Function.update_of_ne (vReg_ne_J (by omega)),
          Function.update_of_ne (vReg_ne_R (by omega)), hVk i i.isLt]; simp [addrN]
      have hrj : rhoOf g rj = ρ := by
        rw [← hrho]; unfold rhoOf; rw [hV iR hRJ]
      have hs : M.step rj = .write (g.addr ⟨j, by omega⟩) (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩)
          (Function.update rj iJ (Word.ofNat w (g.k + 1 + j + 1))) := by
        rw [hM rj hQj (by rw [hG']; exact hgn)]
        have hfin : (⟨(rj iJ).val - g.k - 1, by omega⟩ : Fin g.k) = ⟨j, by omega⟩ := Fin.ext (by simp; omega)
        simp only [embedStep, hG', hg, dif_neg (show ¬ (rj iJ).val < g.k by omega),
          dif_neg (show ¬ (rj iJ).val = g.k by omega), dif_pos (show (rj iJ).val < 2 * g.k + 1 by omega)]
        rw [hfin, hvals, hrj, hJ']
      have hm' : memW g mem ρ (j + 1) = Function.update (memW g mem ρ j) (g.addr ⟨j, by omega⟩)
          (g.f (fun i => mem (g.addr i)) ρ ⟨j, by omega⟩) := by
        simp [memW, show j < g.k by omega]
      rw [hm']
      refine ⟨_, (hex.trans (DetExec.write hs (DetExec.refl _ _))).cast ?_ (by omega), ?_, ?_, ?_⟩
      · simp [List.range_succ, addrN, show j < g.k by omega]
      · rw [idx_upd _ _ _ hJG hJGh, hG']
      · rw [Function.update_self]; exact ofNat_val (by omega)
      · intro i hi; rw [Function.update_of_ne hi, hV i hi]
  obtain ⟨rw', hexw, hGw, hJw, hKw⟩ := hwrite g.k le_rfl
  have hQw : Q rw' := hQ r rw' (fun i hi => by
    rw [hKw i (kept_ne_scratch hi (Or.inr (Or.inr rfl))), hr0,
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inr rfl))),
      Function.update_of_ne (kept_ne_scratch hi (Or.inr (Or.inl rfl))),
      hKk i (kept_ne_scratch hi (Or.inr (Or.inr rfl)))
        (fun i' hi' => kept_ne_scratch hi (vReg_scratch (by omega)))]) hQr
  have hskip : M.step rw' = .sample 1 Nat.one_pos (fun _ => advance rw') := by
    rw [hM rw' hQw (by rw [hGw]; exact hgn)]
    simp only [embedStep, hGw, hg, dif_neg (show ¬ (rw' iJ).val < g.k by omega),
      dif_neg (show ¬ (rw' iJ).val = g.k by omega), dif_neg (show ¬ (rw' iJ).val < 2 * g.k + 1 by omega)]
  have hadv : advance rw' = setIdx r (gi + 1) := by
    funext i
    unfold advance
    by_cases hs : Scratch i
    · rw [if_pos hs, setIdx_kept _ _ _ (scratch_ne_G hs) (scratch_ne_Gh hs), hC i hs]
    · rw [if_neg hs, hGw]
      by_cases h1 : i = iG
      · subst h1; unfold setIdx; rw [Function.update_of_ne (by decide), Function.update_self,
          Function.update_of_ne (by decide), Function.update_self]
      · by_cases h2 : i = iGh
        · subst h2; unfold setIdx; rw [Function.update_self, Function.update_self]
        · rw [setIdx_kept _ _ _ h1 h2, setIdx_kept _ _ _ h1 h2, hKw i (fun e => hs (Or.inr (Or.inr e))),
            hr0, Function.update_of_ne (fun e => hs (Or.inr (Or.inr e))),
            Function.update_of_ne (fun e => hs (Or.inr (Or.inl e))),
            hKk i (fun e => hs (Or.inr (Or.inr e))) (fun i' hi' e => hs (e ▸ vReg_scratch (by omega)))]
  rw [show g.k + 1 + f = g.k + (f + 1) by omega, hexw.run_prefix, Machine.run_succ_skip M O _ _ _ hskip, hadv, memW_full, PMF.map_comp,
    prependOut_append]
  rfl
include hQ hM in
theorem circuit_run (hlen : c.length < 2 ^ w * 2 ^ w) (hk : OblivCircuit.Circuit.MaxArity c 512)
    (hm : OblivCircuit.Circuit.MaxSample c (2 ^ w)) (h2k : ∀ g ∈ c, 2 * g.k + 2 < 2 ^ w) :
    ∀ n gi (r : Rg w) (mem : Mem w) (d : Circ w), gi + n = c.length → c.drop gi = d →
      Q r → Clean r → idx r = gi → ∀ f,
      M.run O (2 * OblivCircuit.Circuit.cost d + 2 * d.length + f) r mem =
        (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d)).bind fun t =>
          (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run d t mem)).map
            (prependOut (circTrace d)) := by
  intro n
  induction n with
  | zero =>
    intro gi r mem d hn hd hQr hC hG f
    have : d = [] := by rw [← hd]; simp; omega
    subst this
    have hr : setIdx r c.length = r := by rw [← hn, add_zero, ← hG, setIdx_idx]
    simp only [OblivCircuit.Circuit.cost, List.map_nil, List.sum_nil, List.length_nil, mul_zero,
      zero_add, hr, circTrace, List.flatMap_nil, prependOut_nil, PMF.map_id]
    exact (PMF.bind_const _ _).symm
  | succ n ih =>
    intro gi r mem d hn hd hQr hC hG f
    obtain ⟨g, d', rfl⟩ : ∃ g d', d = g :: d' := by
      cases d with
      | nil => exfalso; have := congrArg List.length hd; simp at this; omega
      | cons g d' => exact ⟨g, d', rfl⟩
    have hgmem : g ∈ c := List.mem_of_mem_drop (by rw [hd]; simp)
    have hg : gateAt c gi = some g := by simp [gateAt, hd]
    have hd' : c.drop (gi + 1) = d' := by rw [← List.drop_drop, hd]; rfl
    have hcost : 2 * OblivCircuit.Circuit.cost (g :: d') + 2 * (g :: d').length + f =
        2 * g.k + 2 + (2 * OblivCircuit.Circuit.cost d' + 2 * d'.length + f) := by
      simp [OblivCircuit.Circuit.cost]; ring
    rw [hcost, gate_run c M O Q hQ hM g gi hg (hk g hgmem) (hm g hgmem) (h2k g hgmem) (by omega)
      r mem hQr hC hG]
    have hQ' : Q (setIdx r (gi + 1)) := hQ r _ (fun i hi => setIdx_kept _ _ _ hi.2.1 hi.2.2) hQr
    have hC' : Clean (setIdx r (gi + 1)) := fun i hi => by
      rw [setIdx_kept _ _ _ (scratch_ne_G hi) (scratch_ne_Gh hi)]; exact hC i hi
    have hG' : idx (setIdx r (gi + 1)) = gi + 1 := idx_setIdx _ _ (by omega)
    simp_rw [ih (gi + 1) _ _ d' (by omega) hd' hQ' hC' hG' f, setIdx_setIdx]
    have hu : ∀ {β : Type} (F : Fin g.m × OblivCircuit.Circuit.Tape d' → PMF β),
        (PMF.uniformOfFintype (Fin g.m × OblivCircuit.Circuit.Tape d')).bind F =
          (PMF.uniformOfFintype (Fin g.m)).bind fun ρ =>
            (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape d')).bind fun t => F (ρ, t) := by
      intro β F
      rw [uniform_prod, PMF.bind_bind]
      congr 1; funext ρ; rw [PMF.bind_map]; rfl
    rw [eq_comm]
    refine (hu (fun t => PMF.map (prependOut (circTrace (g :: d')))
      (M.run O f (setIdx r c.length) (OblivCircuit.Circuit.run (g :: d') t mem)))).trans ?_
    congr 1; funext ρ
    rw [PMF.map_bind]
    congr 1; funext t
    rw [PMF.map_comp, prependOut_append]
    rfl
end run
end SmallX.EmbedR960
end
section
set_option autoImplicit false
namespace CombX.CircCall
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall SmallX.EmbedR960
variable {w : ℕ}
theorem zero_clean : Clean (fun _ => Word.zero w : Regs w 960) := fun _ _ => rfl
theorem zero_idx : idx (fun _ => Word.zero w : Regs w 960) = 0 := by
  simp [idx, Word.zero]
theorem embedR_run (cc : Circ w) (O : Oracle w) (hlen : cc.length < 2 ^ w * 2 ^ w)
    (hk : OblivCircuit.Circuit.MaxArity cc 512) (hm : OblivCircuit.Circuit.MaxSample cc (2 ^ w))
    (h2k : ∀ g ∈ cc, 2 * g.k + 2 < 2 ^ w) (mem : Mem w) :
    (embedR cc).run O (2 * OblivCircuit.Circuit.cost cc + 2 * cc.length + 1)
        (fun _ => Word.zero w) mem =
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape cc)).map fun t =>
        some (setIdx (fun _ => Word.zero w) cc.length, OblivCircuit.Circuit.run cc t mem,
          circTrace cc) := by
  have h := circuit_run cc (embedR cc) O (fun _ => True) (fun _ _ _ _ => trivial)
    (fun _ _ _ => rfl) hlen hk hm h2k cc.length 0 (fun _ => Word.zero w) mem cc (by simp)
    (by simp) trivial zero_clean zero_idx 1
  rw [h]
  have hidx : idx (setIdx (fun _ => Word.zero w : Regs w 960) cc.length) = cc.length :=
    idx_setIdx _ _ hlen
  have hhalt : ∀ m : Mem w, (embedR cc).run O 1 (setIdx (fun _ => Word.zero w) cc.length) m =
      PMF.pure (some (setIdx (fun _ => Word.zero w) cc.length, m, [])) := by
    intro m
    have hs : (embedR cc).step (setIdx (fun _ => Word.zero w) cc.length) = .halt := by
      show embedStep cc _ = _
      unfold embedStep
      rw [hidx, show gateAt cc cc.length = none by simp [gateAt]]
    rw [Machine.run, hs]
  simp only [hhalt, PMF.pure_map]
  rw [← PMF.bind_pure_comp]
  congr 1; funext t
  simp [PerfORAM.prependOut]
end CombX.CircCall
end
section
set_option autoImplicit false
namespace CombX.PhCall
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA SmallX.EmbedR960
variable {w : ℕ}
theorem ext_setT (r0 : Regs w 990) (W : Regs w 960) (pc q : ℕ) (f k b c : Word w) :
    ext (setT r0 pc q f k b c) W = setT (ext r0 W) pc q f k b c := by
  funext i
  by_cases h : (i : ℕ) < 960 + 3
  · have h1 : i ≠ pcR := by intro e; subst e; simp [pcR] at h
    have h2 : i ≠ RouteA.iR := by intro e; subst e; simp [RouteA.iR] at h
    have h3 : i ≠ tF := by intro e; subst e; simp [tF] at h
    have h4 : i ≠ tK := by intro e; subst e; simp [tK] at h
    have h5 : i ≠ tB := by intro e; subst e; simp [tB] at h
    have h6 : i ≠ tC := by intro e; subst e; simp [tC] at h
    simp only [ext, setT, dif_pos h, h1, h2, h3, h4, h5, h6, if_false]
  · simp only [ext, setT, dif_neg h]
theorem ext_setCnt (r : Regs w 990) (W : Regs w 960) (k : ℕ) :
    ext (setCnt r k) W = setCnt (ext r W) k := by
  funext i
  unfold ext setCnt
  by_cases h : (i : ℕ) < 960 + 3
  · rw [dif_pos h]
    have h1 : i ≠ iLo := by intro e; subst e; simp [iLo] at h
    have h2 : i ≠ iHi := by intro e; subst e; simp [iHi] at h
    rw [Function.update_of_ne h2, Function.update_of_ne h1, dif_pos h]
  · rw [dif_neg h]
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | (rw [dif_neg h])
theorem setPc_aS (r0 : Regs w 990) (pc pc' q : ℕ) (f k b c : Word w) (cn : ℕ) :
    setPc (aS r0 pc q f k b c cn) pc' = aS r0 pc' q f k b c cn := by
  funext i
  unfold setPc aS setT setCnt
  simp only [Function.update_apply]
  by_cases h : i = pcR
  · subst h; simp [pcR, iLo, iHi]
  · rw [if_neg h]
    split_ifs <;> first | rfl | (exfalso; simp_all [pcR, iLo, iHi])
theorem winS_aS (r0 : Regs w 990) (W : Regs w 960) (pc pc1 q : ℕ) (f k b c : Word w) (cn : ℕ) :
    winS (aS r0 pc q f k b c cn) W pc1 = aS (ext r0 W) pc1 q f k b c cn := by
  unfold winS
  rw [show aS r0 pc q f k b c cn = setCnt (setT r0 pc q f k b c) cn from rfl, ext_setCnt,
    ext_setT]
  exact setPc_aS _ pc pc1 q f k b c cn
theorem retS_aS (cl : CallS w) (pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2) (r0 : Regs w 990)
    (W ri : Regs w 960) (pc1 q : ℕ) (f k b c : Word w) (cn k' : ℕ) :
    retS cl (aS (ext r0 W) pc1 q f k b c cn) ri k' = aS (ext r0 ri) pc2 q f k b c k' := by
  unfold retS
  rw [hret, show aS (ext r0 W) pc1 q f k b c cn = setCnt (setT (ext r0 W) pc1 q f k b c) cn from rfl,
    ext_setCnt, setCnt_setCnt, ← ext_setT, ext_ext, ext_setT]
  exact setPc_aS _ pc1 pc2 q f k b c k'
section call
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem callPh {α : Type*} (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2) (W : Regs w 960)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (fu f2 : ℕ) (mem : Mem w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) W pc1))
    (hD : D (aS (ext r0 W) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 W) pc1 q f k b c cn) = some cl)
    (μ : PMF α) (g : α → Regs w 960 × Mem w × Trace)
    (he : cl.M.run O fu W (view cl.base cl.Sp mem) = μ.map (fun x => some (g x)))
    (hg : ∀ x ∈ μ.support, (∀ e ∈ (g x).2.2, e.2 < cl.Sp) ∧ cn + (g x).2.2.length ≤ cl.C ∧
      none ∉ ((gM P D Cm Sm ctl0).run O f2 (aS (ext r0 (g x).1) pc2 q f k b c
        (cn + (g x).2.2.length)) (merge cl.base cl.Sp mem (g x).2.1)).support) :
    (gM P D Cm Sm ctl0).run O (1 + (fu + 1 + f2)) (aS r0 pc q f k b c cn) mem =
      μ.bind fun x => ((gM P D Cm Sm ctl0).run O f2
        (aS (ext r0 (g x).1) pc2 q f k b c (cn + (g x).2.2.length))
        (merge cl.base cl.Sp mem (g x).2.1)).map (Machine.appendOut (relT cl.base (g x).2.2)) := by
  have hcnt : cnt (aS r0 pc q f k b c cn) = cn := aS_cnt _ _ _ _ _ _ _ _ hcn
  have hwin := winS_aS r0 W pc pc1 q f k b c cn
  rw [hwin] at hc
  have hs : rd h960 (aS (ext r0 W) pc1 q f k b c cn) = W := by
    rw [show aS (ext r0 W) pc1 q f k b c cn = setCnt (setT (ext r0 W) pc1 q f k b c) cn from rfl,
      rd_setCnt, ← ext_setT, rd_ext']
  have := setcall_map O hP cl hC fu f2 _ mem _ hPr hc hD hPs W hs μ g he (fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hg x hx
    refine ⟨h1, by rw [hcnt]; exact h2, ?_⟩
    rw [hcnt, retS_aS cl pc2 hret]; exact h3)
  simp only [hcnt, retS_aS cl pc2 hret] at this
  exact this
theorem circPh (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w) (cc : Circ w)
    (hM : cl.M = embedR cc) (hlen : cc.length < 2 ^ w * 2 ^ w)
    (hk : OblivCircuit.Circuit.MaxArity cc 512) (hm : OblivCircuit.Circuit.MaxSample cc (2 ^ w))
    (h2k : ∀ g ∈ cc, 2 * g.k + 2 < 2 ^ w) (hadr : ∀ g ∈ cc, ∀ i, g.addr i < cl.Sp)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (f2 : ℕ) (mem : Mem w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) (fun _ => Word.zero w : Regs w 960) pc1))
    (hD : D (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = some cl)
    (hbud : cn + 2 * OblivCircuit.Circuit.cost cc ≤ cl.C)
    (hnf : ∀ t : OblivCircuit.Circuit.Tape cc, none ∉ ((gM P D Cm Sm ctl0).run O f2
      (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) cc.length)) pc2 q f k b c
        (cn + 2 * OblivCircuit.Circuit.cost cc))
      (merge cl.base cl.Sp mem (OblivCircuit.Circuit.run cc t (view cl.base cl.Sp mem)))).support) :
    (gM P D Cm Sm ctl0).run O
        (1 + ((2 * OblivCircuit.Circuit.cost cc + 2 * cc.length + 1) + 1 + f2))
        (aS r0 pc q f k b c cn) mem =
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape cc)).bind fun t =>
        ((gM P D Cm Sm ctl0).run O f2
          (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) cc.length)) pc2 q f k b c
            (cn + 2 * OblivCircuit.Circuit.cost cc))
          (merge cl.base cl.Sp mem (OblivCircuit.Circuit.run cc t (view cl.base cl.Sp mem)))).map
          (Machine.appendOut (relT cl.base (SmallX.EmbedR960.circTrace cc))) := by
  have hlenT : (circTrace cc).length = 2 * OblivCircuit.Circuit.cost cc := circTrace_length cc
  have he : cl.M.run O (2 * OblivCircuit.Circuit.cost cc + 2 * cc.length + 1)
      (fun _ => Word.zero w : Regs w 960) (view cl.base cl.Sp mem) =
      (PMF.uniformOfFintype (OblivCircuit.Circuit.Tape cc)).map fun t =>
        some ((fun t => (setIdx (fun _ => Word.zero w : Regs w 960) cc.length,
          OblivCircuit.Circuit.run cc t (view cl.base cl.Sp mem), circTrace cc)) t) := by
    rw [hM]; exact CircCall.embedR_run cc O hlen hk hm h2k _
  have := callPh O hP cl hC pc pc1 pc2 hret (fun _ => Word.zero w : Regs w 960) r0 q f k b c cn hcn _ f2 mem
    hPr hc hD hPs _ _ he (fun t _ => by
      refine ⟨?_, ?_, ?_⟩
      · intro e he'
        simp only [circTrace, List.mem_flatMap] at he'
        obtain ⟨g, hg, he'⟩ := he'
        simp only [gateTrace, List.mem_append, List.mem_map, List.mem_range] at he'
        rcases he' with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
          · simp only [addrN, dif_pos hi]; exact hadr g hg _
      · simp only; rw [hlenT]; exact hbud
      · simp only; rw [hlenT]; exact hnf t)
  simp only [hlenT] at this
  exact this
end call
end CombX.PhCall
end
section
namespace PerfORAM
open OblivCircuit Circ
variable {w : ℕ}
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
namespace CombX.Prune0
open OblivCircuit PerfORAM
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
theorem mem_prune {c : Circuit W} {g : Gate W} (h : g ∈ prune c) : g ∈ c := (List.mem_filter.mp h).1
theorem exists_tape (c : Circuit W) (t : (prune c).Tape) (mem : ℕ → W) :
    ∃ t0 : c.Tape, Circuit.run c t0 mem = Circuit.run (prune c) t mem := by
  have h : Circuit.run (prune c) t mem ∈ (RunD (prune c) mem).support := by
    unfold RunD; rw [PMF.support_map]; exact ⟨t, PMF.mem_support_uniformOfFintype t, rfl⟩
  rw [RunD_prune] at h
  unfold RunD at h; rw [PMF.support_map] at h
  obtain ⟨t0, -, h0⟩ := h
  exact ⟨t0, h0⟩
end CombX.Prune0
end
section
set_option autoImplicit false
namespace CombX.Compact
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Place SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit Rec readRecs loadRecs)
variable {w : ℕ}
theorem tc_ex (w n : ℕ) :
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * 3 * n ∧
      ∃ σ : (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w 3) (t : c.Tape),
        n < 2 ^ w → readRecs w 3 n 0 (c.run t (loadRecs x)) =
          x ∘ σ (fun i => mkC (OptCompact.header (by norm_num) (x i))) ∧
        OptCompact.IsTightCompaction (fun r => mkC (OptCompact.header (by norm_num) r)) x
          (readRecs w 3 n 0 (c.run t (loadRecs x))) := by
  by_cases hn : n < 2 ^ w
  · obtain ⟨c, h1, h2, h3, σ, h4⟩ := OptCompact.tight_compaction w 3 n (by norm_num) mkC hn
    exact ⟨c, h1, h2, h3, σ, fun x t _ => h4 x t⟩
  · exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, by simp [Circuit.cost],
      fun _ => Equiv.refl _, fun x t h => absurd h hn⟩
theorem cTC_det (w n : ℕ) : (cTC w n).Deterministic := fun g hg =>
  (Classical.epsilon_spec (tc_ex w n)).1 g (CombX.Prune0.mem_prune hg)
theorem cTC_arity (w n : ℕ) : (cTC w n).MaxArity 8 := fun g hg =>
  (Classical.epsilon_spec (tc_ex w n)).2.1 g (CombX.Prune0.mem_prune hg)
theorem tc_out (n : ℕ) (hn : n < 2 ^ w) (x : Fin n → Rec w 3) (u : (cTC w n).Tape) :
    OptShuffle.output (cTC w n) u x = x ∘ σTC w n (mks x) ∧
      OptCompact.IsTightCompaction (fun r => mkC (OptCompact.header (by norm_num) r)) x
        (x ∘ σTC w n (mks x)) := by
  obtain ⟨u0, hu0⟩ := CombX.Prune0.exists_tape _ u (loadRecs x)
  have h := Classical.epsilon_spec (Classical.epsilon_spec (tc_ex w n)).2.2.2 x u0 hn
  unfold OptShuffle.output
  rw [show Circuit.run (cTC w n) u (loadRecs x) = _ from hu0.symm]
  exact ⟨h.1, h.1 ▸ h.2⟩
theorem ccTC_run (n : ℕ) (hn : n < 2 ^ w) (t : (ccTC w n).Tape) (mem : ℕ → Word w)
    (hz : ∀ a, 3 * n ≤ a → a < 3 * n + (cTC w n).cost → mem a = Word.zero w) :
    (ccTC w n).run t mem =
      writeRecs mem 0 (readRecs w 3 n 0 mem ∘ σTC w n (mks (readRecs w 3 n 0 mem))) := by
  unfold ccTC
  rw [place_run _ 3 n (by norm_num) t mem hz, (tc_out n hn _ _).1]
section phase
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem compPh (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w) (n : ℕ)
    (hn : n < 2 ^ w) (hw : 16 ≤ w)
    (hM : cl.M = embedR (ccTC w n)) (hlen : (ccTC w n).length < 2 ^ w * 2 ^ w)
    (hSp : 3 * n + (cTC w n).cost ≤ cl.Sp)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (f2 : ℕ) (mem : Mem w)
    (hz : ∀ a, 3 * n ≤ a → a < 3 * n + (cTC w n).cost → mem (cl.base + a) = Word.zero w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) (fun _ => Word.zero w) pc1))
    (hD : D (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = some cl)
    (hbud : cn + 2 * (ccTC w n).cost ≤ cl.C)
    (hnf : none ∉ ((gM P D Cm Sm ctl0).run O f2
      (aS (ext r0 (setIdx (fun _ => Word.zero w) (ccTC w n).length)) pc2 q f k b c
        (cn + 2 * (ccTC w n).cost))
      (merge cl.base cl.Sp mem (writeRecs (view cl.base cl.Sp mem) 0
        (readRecs w 3 n 0 (view cl.base cl.Sp mem) ∘
          σTC w n (mks (readRecs w 3 n 0 (view cl.base cl.Sp mem))))))).support) :
    (gM P D Cm Sm ctl0).run O
        (1 + ((2 * (ccTC w n).cost + 2 * (ccTC w n).length + 1) + 1 + f2))
        (aS r0 pc q f k b c cn) mem =
      ((gM P D Cm Sm ctl0).run O f2
          (aS (ext r0 (setIdx (fun _ => Word.zero w) (ccTC w n).length)) pc2 q f k b c
            (cn + 2 * (ccTC w n).cost))
          (merge cl.base cl.Sp mem (writeRecs (view cl.base cl.Sp mem) 0
            (readRecs w 3 n 0 (view cl.base cl.Sp mem) ∘
              σTC w n (mks (readRecs w 3 n 0 (view cl.base cl.Sp mem))))))).map
        (Machine.appendOut (relT cl.base (SmallX.EmbedR960.circTrace (ccTC w n)))) := by
  have hzv : ∀ a, 3 * n ≤ a → a < 3 * n + (cTC w n).cost →
      view cl.base cl.Sp mem a = Word.zero w := by
    intro a h1 h2; unfold view; rw [if_pos (by omega)]; exact hz a h1 h2
  have hrun : ∀ t, (ccTC w n).run t (view cl.base cl.Sp mem) =
      writeRecs (view cl.base cl.Sp mem) 0 (readRecs w 3 n 0 (view cl.base cl.Sp mem) ∘
        σTC w n (mks (readRecs w 3 n 0 (view cl.base cl.Sp mem)))) :=
    fun t => ccTC_run n hn t _ hzv
  have hadr : ∀ g ∈ ccTC w n, ∀ i, g.addr i < cl.Sp := fun g hg i => by
    have := placeC_addr (cTC w n) 3 n g hg i; omega
  have hk : (ccTC w n).MaxArity 512 := fun g hg =>
    (placeC_arity (cTC_arity w n) (by norm_num) 3 n g hg).trans (by norm_num)
  have hm : (ccTC w n).MaxSample (2 ^ w) := fun g hg => by
    have := (placeC_sample (M := 1) (fun g hg => (cTC_det w n g hg).le) le_rfl 3 n) g hg
    exact this.trans Nat.one_le_two_pow
  have h2k : ∀ g ∈ ccTC w n, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := hk g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have := circPh O hP cl hC (ccTC w n) hM hlen hk hm h2k hadr pc pc1 pc2 hret r0 q f k b c cn hcn
    f2 mem hPr hc hD hPs hbud (fun t => by rw [hrun t]; exact hnf)
  rw [this]
  simp_rw [hrun]
  exact PMF.bind_const _ _
end phase
end CombX.Compact
end
section
set_option autoImplicit false
namespace CombX.LoopNF
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Loop
variable {w K' : ℕ}
theorem none_map_appendOut (t : Trace) (μ : PMF (Option (Regs w K' × Mem w × Trace))) :
    none ∈ (μ.map (Machine.appendOut t)).support ↔ none ∈ μ.support := by
  rw [PMF.support_map]
  constructor
  · rintro ⟨y, hy, hy'⟩
    rcases y with _ | y
    · exact hy
    · simp [Machine.appendOut] at hy'
  · intro h; exact ⟨none, h, rfl⟩
theorem nf_bind {α : Type*} (p : PMF α) (f : α → PMF (Option (Regs w K' × Mem w × Trace)))
    (h : ∀ a ∈ p.support, none ∉ (f a).support) : none ∉ (p.bind f).support := by
  rw [PMF.support_bind]
  simp only [Set.mem_iUnion, not_exists]
  exact fun a ha => h a ha
theorem loopLaw_succ_mem {α : Type} (κ : List α → PMF α) (τ : List α → α → Trace) (k : ℕ)
    (h : List α) (x : α) (hx : x ∈ (κ h).support) (p : List α × Trace)
    (hp : p ∈ (loopLaw κ τ k (h ++ [x])).support) :
    (p.1, τ h x ++ p.2) ∈ (loopLaw κ τ (k + 1) h).support := by
  simp only [loopLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image]
  exact ⟨x, hx, p, hp, rfl⟩
theorem bcs' {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
end CombX.LoopNF
end
section
set_option autoImplicit false
namespace CombX.RDLoop
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Place CombX.Compact CombX.Loop CombX.LoopNF SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit Rec readRecs loadRecs)
variable {w : ℕ}
theorem rd_ex (w μ : ℕ) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧ c.cost ≤ 2 ^ 1002 * 3 * μ ∧
      (μ < 2 ^ w → ∀ (dum : Rec w 3) (x y : Fin μ → Rec w 3),
        (∀ i, mkC (OptCompact.header (by norm_num) (x i)) = false → x i = dum) →
        OblivCircuit.uprob (fun ω : {π : Equiv.Perm (Fin μ) //
              ∀ i, mkC (OptCompact.header (by norm_num) (x i)) = false → π i = i} × c.Tape =>
            OptShuffle.output c ω.2 (x ∘ ω.1.1) = y) =
          OblivCircuit.uprob (fun π : Equiv.Perm (Fin μ) => x ∘ π = y)) := by
  by_cases hn : μ < 2 ^ w
  · obtain ⟨c, h1, h2, h3, h4⟩ := OptShuffle.intersperse_rd w 3 μ (by norm_num) mkC hn
    exact ⟨c, h1, h2, h3, fun _ => h4⟩
  · exact ⟨[], fun _ h => by simp at h, fun _ h => by simp at h, by simp [Circuit.cost],
      fun h => absurd h hn⟩
theorem cRD_arity (w μ : ℕ) : (cRD w μ).MaxArity 8 := fun g hg =>
  (Classical.epsilon_spec (rd_ex w μ)).1 g (CombX.Prune0.mem_prune hg)
theorem cRD_sample (w μ : ℕ) : (cRD w μ).MaxSample (2 ^ w) := fun g hg =>
  (Classical.epsilon_spec (rd_ex w μ)).2.1 g (CombX.Prune0.mem_prune hg)
end CombX.RDLoop
end
section
set_option autoImplicit false
namespace CombX.PiF
variable {α β : Type*}
theorem piF_zero (μ : Fin 0 → PMF α) : piF 0 μ = PMF.pure fun i => i.elim0 := rfl
theorem piF_succ (B : ℕ) (μ : Fin (B + 1) → PMF α) :
    piF (B + 1) μ = (μ 0).bind fun a => (piF B (fun j => μ j.succ)).map (Fin.cons a) := rfl
theorem piF_congr (B : ℕ) (μ ν : Fin B → PMF α) (h : ∀ j, μ j = ν j) : piF B μ = piF B ν := by
  rw [funext h]
theorem mem_support_piF : ∀ (B : ℕ) (μ : Fin B → PMF α) (a : Fin B → α),
    a ∈ (piF B μ).support → ∀ j, a j ∈ (μ j).support
  | 0, _, _, _ => fun j => j.elim0
  | B + 1, μ, a, ha => by
    rw [piF_succ, PMF.mem_support_bind_iff] at ha
    obtain ⟨a0, h0, h1⟩ := ha
    rw [PMF.support_map] at h1
    obtain ⟨a', h2, rfl⟩ := h1
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using h0
    · simpa using mem_support_piF B _ a' h2 j
end CombX.PiF
end
section
set_option autoImplicit false
namespace CombX.RDBins
open OblivRAM OblivCircuit CombX.Call CombX.RDLoop CombX.Place CombX.PiF CombX.RDUnif PerfORAM PerfORAM.Circ
variable {w : ℕ}
theorem setRegs_out (q : RDP) (m : Mem w) (R : ℕ → Mem w) :
    ∀ k a, (∀ j < k, a < bb q j ∨ bb q j + q.st ≤ a) → setRegs q m k R a = m a
  | 0, _, _ => rfl
  | k + 1, a, h => by
    show merge (bb q k) q.st (setRegs q m k R) (R k) a = m a
    unfold merge
    rw [if_neg (by have := h k (by omega); omega)]
    exact setRegs_out q m R k a (fun j hj => h j (by omega))
end CombX.RDBins
end
section
set_option autoImplicit false
namespace CombX.BuildPh
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Loop CombX.LoopNF
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem nf_eq {X : Type} (d : X) (p : PMF (Option X)) (h : none ∉ p.support) :
    p = (nfLaw d p).map some := by
  unfold nfLaw
  rw [PMF.map_comp]
  conv_lhs => rw [← PMF.map_id p]
  refine (PMF.map_congr_of_support ?_).symm
  intro o ho
  rcases o with _ | x
  · exact absurd ho h
  · rfl
where
  PMF.map_congr_of_support {α β : Type} {p : PMF α} {f g : α → β}
      (hfg : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
    ext b
    simp only [PMF.map_apply]
    refine tsum_congr fun a => ?_
    by_cases ha : a ∈ p.support
    · rw [hfg a ha]
    · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
theorem mem_nfLaw {X : Type} (d : X) (p : PMF (Option X)) (h : none ∉ p.support) (x : X)
    (hx : x ∈ (nfLaw d p).support) : some x ∈ p.support := by
  unfold nfLaw at hx
  rw [PMF.support_map] at hx
  obtain ⟨o, ho, rfl⟩ := hx
  rcases o with _ | y
  · exact absurd ho h
  · exact ho
section phase
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w)
theorem buildPh (hP : CtlDep P) (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w)
    (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2) (W : Regs w 960)
    (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
    (fu f2 : ℕ) (mem : Mem w)
    (hPr : P (aS r0 pc q f k b c cn) = none)
    (hc : ctl0 (aS r0 pc q f k b c cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) W pc1))
    (hD : D (aS (ext r0 W) pc1 q f k b c cn) = false)
    (hPs : P (aS (ext r0 W) pc1 q f k b c cn) = some cl)
    (hin : none ∉ (cl.M.run O fu W (view cl.base cl.Sp mem)).support)
    (hg : ∀ x : Res w, some x ∈ (cl.M.run O fu W (view cl.base cl.Sp mem)).support →
      (∀ e ∈ x.2.2, e.2 < cl.Sp) ∧ cn + x.2.2.length ≤ cl.C ∧
      none ∉ ((gM P D Cm Sm ctl0).run O f2 (aS (ext r0 x.1) pc2 q f k b c
        (cn + x.2.2.length)) (merge cl.base cl.Sp mem x.2.1)).support) :
    (gM P D Cm Sm ctl0).run O (1 + (fu + 1 + f2)) (aS r0 pc q f k b c cn) mem =
      (nfLaw dRes (cl.M.run O fu W (view cl.base cl.Sp mem))).bind fun x =>
        ((gM P D Cm Sm ctl0).run O f2 (aS (ext r0 x.1) pc2 q f k b c (cn + x.2.2.length))
          (merge cl.base cl.Sp mem x.2.1)).map (Machine.appendOut (relT cl.base x.2.2)) :=
  callPh O hP cl hC pc pc1 pc2 hret W r0 q f k b c cn hcn fu f2 mem hPr hc hD hPs _ id
    (nf_eq dRes _ hin) (fun x hx => hg x (mem_nfLaw dRes _ hin x hx))
end phase
theorem run_loop_nfR {K' : ℕ} {α : Type} (N : Machine w K') (O : Oracle w)
    (st : List α → Regs w K' × Mem w) (κ : List α → PMF α) (τ : List α → α → Trace) (c K : ℕ)
    (R : List α → Prop) (hR : ∀ h x, R h → x ∈ (κ h).support → R (h ++ [x]))
    (hstep : ∀ h F, R h → h.length < K →
      (∀ x ∈ (κ h).support, none ∉ (N.run O F (st (h ++ [x])).1 (st (h ++ [x])).2).support) →
      N.run O (c + F) (st h).1 (st h).2 =
        (κ h).bind fun x => (N.run O F (st (h ++ [x])).1 (st (h ++ [x])).2).map
          (Machine.appendOut (τ h x))) :
    ∀ k h F, R h → h.length + k ≤ K →
      (∀ p ∈ (loopLaw κ τ k h).support, none ∉ (N.run O F (st p.1).1 (st p.1).2).support) →
      N.run O (k * c + F) (st h).1 (st h).2 =
        (loopLaw κ τ k h).bind fun p => (N.run O F (st p.1).1 (st p.1).2).map
          (Machine.appendOut p.2) := by
  intro k
  induction k with
  | zero =>
    intro h F _ _ _
    simp only [Nat.zero_mul, Nat.zero_add, loopLaw, PMF.pure_bind]
    conv_lhs => rw [← PMF.map_id (N.run O F (st h).1 (st h).2)]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  | succ k ih =>
    intro h F hRh hk hnf
    have hIH : ∀ x ∈ (κ h).support, N.run O (k * c + F) (st (h ++ [x])).1 (st (h ++ [x])).2 =
        (loopLaw κ τ k (h ++ [x])).bind fun p => (N.run O F (st p.1).1 (st p.1).2).map
          (Machine.appendOut p.2) := fun x hx =>
      ih _ _ (hR h x hRh hx) (by simp; omega)
        fun p hp => hnf (p.1, τ h x ++ p.2) (loopLaw_succ_mem κ τ k h x hx p hp)
    rw [show (k + 1) * c + F = c + (k * c + F) by ring, hstep h _ hRh (by omega) (fun x hx => by
      rw [hIH x hx]
      refine nf_bind _ _ fun p hp => ?_
      rw [none_map_appendOut]
      exact hnf (p.1, τ h x ++ p.2) (loopLaw_succ_mem κ τ k h x hx p hp)), loopLaw, PMF.bind_bind]
    refine bcs' _ _ _ fun x hx => ?_
    rw [hIH x hx, PMF.map_bind, PMF.bind_map]
    congr 1; funext p
    simp only [Function.comp_apply, PMF.map_comp]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
theorem memF_snoc (q : BLP w) (h : List (Res w)) (x : Res w) :
    ∀ k m, memF q k m (h ++ [x]) = merge (q.bA + q.st * (k + h.length)) q.st (memF q k m h) x.2.1 := by
  induction h with
  | nil => intro k m; simp [memF]
  | cons y h ih =>
    intro k m
    simp only [List.cons_append, memF, List.length_cons]
    rw [ih]; congr 2; ring
theorem baseB_snoc (r0 : Regs w 990) (h : List (Res w)) (x : Res w) :
    baseB r0 (h ++ [x]) = ext (baseB r0 h) x.1 := by
  unfold baseB; rw [List.foldl_append]; rfl
theorem cnB_snoc (c0 : ℕ) (h : List (Res w)) (x : Res w) :
    cnB c0 (h ++ [x]) = cnB c0 h + x.2.2.length := by
  unfold cnB; simp [List.sum_append]; ring
def stB (q : BLP w) (r0 : Regs w 990) (c0 : ℕ) (m : Mem w) (h : List (Res w)) :
    Regs w 990 × Mem w :=
  (aS (baseB r0 h) q.p0 h.length (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)
    (cnB c0 h), memF q 0 m h)
def exB (q : BLP w) (r0 : Regs w 990) (c0 : ℕ) (m : Mem w) (h : List (Res w)) :
    Regs w 990 × Mem w :=
  (aS (baseB r0 h) q.pe 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)
    (cnB c0 h), memF q 0 m h)
theorem pcv_aS (hw : 16 ≤ w) (pc : ℕ) (hpc : pc < 65536) (r' : Regs w 990) (q' : ℕ) (f k b c : Word w)
    (cn : ℕ) : pcv (aS r' pc q' f k b c cn) = pc := aS_pcv hw _ _ _ _ _ _ _ _ hpc
section loop
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (q : BLP w) (hw : 16 ≤ w)
  (hpc : q.p0 < 65536 ∧ q.p1 < 65536 ∧ q.p2 < 65536 ∧ q.pe < 65536 ∧ q.p0 ≠ q.p2 ∧ q.p1 ≠ 0 ∧
    q.p0 ≠ 0 ∧ q.pe ≠ 0)
  (hP : CtlDep P) (hD : ∀ s, pcv s ≠ 0 → D s = false)
  (hph : ∀ s, (pcv s = q.p0 ∨ pcv s = q.p2) → P s = none ∧ ctl0 s = ctlBL q s)
  (hsel : ∀ s, pcv s = q.p1 → (s iR).val < q.B → P s = some (binCall q (s iR).val))
  (hBw : q.B < 2 ^ w) (hCw : q.C < 2 ^ w * 2 ^ w)
  (r0 : Regs w 990) (c0 : ℕ) (m : Mem w)
  (R : List (Res w) → Prop)
  (hRin : ∀ h, R h → h.length < q.B →
    none ∉ (q.M.run O q.fu q.W (view (q.bA + q.st * h.length) q.st (memF q 0 m h))).support ∧
    cnB c0 h < q.C ∧
    ∀ x : Res w, some x ∈ (q.M.run O q.fu q.W
        (view (q.bA + q.st * h.length) q.st (memF q 0 m h))).support →
      (∀ e ∈ x.2.2, e.2 < q.st) ∧ cnB c0 h + x.2.2.length < q.C ∧ R (h ++ [x]))
include hw hpc hP hD hph hsel hBw hCw hRin
theorem iterB (h : List (Res w)) (hR : R h) (hh : h.length < q.B) (F : ℕ)
    (hnf : ∀ x ∈ (κB q O m h).support, none ∉ ((gM P D Cm Sm ctl0).run O F
      (stB q r0 c0 m (h ++ [x])).1 (stB q r0 c0 m (h ++ [x])).2).support) :
    (gM P D Cm Sm ctl0).run O (fuB q + F) (stB q r0 c0 m h).1 (stB q r0 c0 m h).2 =
      (κB q O m h).bind fun x => ((gM P D Cm Sm ctl0).run O F
        (stB q r0 c0 m (h ++ [x])).1 (stB q r0 c0 m (h ++ [x])).2).map
        (Machine.appendOut (τB q h x)) := by
  obtain ⟨hin, hcn, hxs⟩ := hRin h hR hh
  set j := h.length with hj
  set cn := cnB c0 h with hcnd
  set r := baseB r0 h with hr
  set z := Word.zero w with hz
  have hjv : (wd w j).val = j := Nat.mod_eq_of_lt (by omega)
  have hP0 := hph (aS r q.p0 j z z z z cn) (Or.inl (pcv_aS hw q.p0 hpc.1 _ _ _ _ _ _ _))
  have hc : ctl0 (aS r q.p0 j z z z z cn) =
      .sample 1 Nat.one_pos (fun _ => winS (aS r q.p0 j z z z z cn) q.W q.p1) := by
    rw [hP0.2]; unfold ctlBL
    simp only [pcv_aS hw q.p0 hpc.1, (aS_get _ _ _ _ _ _ _ _).2.1, hjv, eq_self_iff_true, if_true,
      if_pos hh]
  have hD1 : D (aS (ext r q.W) q.p1 j z z z z cn) = false :=
    hD _ (by rw [pcv_aS hw q.p1 hpc.2.1]; exact hpc.2.2.2.2.2.1)
  have hPs : P (aS (ext r q.W) q.p1 j z z z z cn) = some (binCall q j) := by
    rw [hsel _ (pcv_aS hw q.p1 hpc.2.1 _ _ _ _ _ _ _)
      (by rw [(aS_get _ _ _ _ _ _ _ _).2.1, hjv]; omega), (aS_get _ _ _ _ _ _ _ _).2.1, hjv]
  have hskip : ∀ (x : Res w) (m' : Mem w) (F' : ℕ), cn + x.2.2.length < q.C →
      (gM P D Cm Sm ctl0).run O (1 + F') (aS (ext r x.1) q.p2 j z z z z (cn + x.2.2.length)) m' =
      (gM P D Cm Sm ctl0).run O F' (aS (ext r x.1) q.p0 (j + 1) z z z z (cn + x.2.2.length)) m' := by
    intro x m' F' hle
    have hP2 := hph (aS (ext r x.1) q.p2 j z z z z (cn + x.2.2.length))
      (Or.inr (pcv_aS hw q.p2 hpc.2.2.1 _ _ _ _ _ _ _))
    have e : ctl0 (aS (ext r x.1) q.p2 j z z z z (cn + x.2.2.length)) =
        .sample 1 Nat.one_pos (fun _ => setT (aS (ext r x.1) q.p2 j z z z z
          (cn + x.2.2.length)) q.p0 (j + 1) z z z z) := by
      rw [hP2.2]; unfold ctlBL
      simp only [pcv_aS hw q.p2 hpc.2.2.1, (aS_get _ _ _ _ _ _ _ _).2.1, hjv,
        if_neg (Ne.symm hpc.2.2.2.2.1), eq_self_iff_true, if_true]
      rfl
    have d := stepS (Cm := Cm) (Sm := Sm) O hw hD (ext r x.1) q.p2 j z z z z
      (cn + x.2.2.length) m' q.p0 (j + 1) hpc.1 hpc.2.2.2.2.2.2.1 hP2.1 (by omega)
      z z z z e
    rw [run_det d]
    conv_rhs => rw [← PMF.map_id ((gM P D Cm Sm ctl0).run O F' _ m')]
    congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
  have hnext : ∀ x, stB q r0 c0 m (h ++ [x]) =
      (aS (ext r x.1) q.p0 (j + 1) z z z z (cn + x.2.2.length),
        merge (q.bA + q.st * j) q.st (memF q 0 m h) x.2.1) := by
    intro x
    unfold stB
    rw [baseB_snoc, cnB_snoc, memF_snoc]
    simp only [List.length_append, List.length_singleton, Nat.zero_add]
    rfl
  have hb := buildPh (Cm := Cm) (Sm := Sm) O hP (binCall q j) hCw q.p0 q.p1 q.p2 (fun x => rfl) q.W
    r j z z z z cn (by omega) q.fu (1 + F) (memF q 0 m h) hP0.1 hc hD1 hPs hin
    (fun x hx => by
      obtain ⟨h1, h2, -⟩ := hxs x hx
      refine ⟨h1, h2.le, ?_⟩
      rw [hskip x _ _ h2]
      have := hnf x (by
        unfold κB nfLaw; rw [PMF.support_map]; exact ⟨some x, hx, rfl⟩)
      rw [hnext] at this
      exact this)
  unfold fuB
  rw [show 1 + (q.fu + 1 + 1) + F = 1 + (q.fu + 1 + (1 + F)) by ring]
  have h0 : stB q r0 c0 m h = (aS r q.p0 j z z z z cn, memF q 0 m h) := rfl
  rw [h0]; simp only
  rw [hb]
  unfold κB
  refine bcs' _ _ _ fun x hx => ?_
  have hx' := hxs x (mem_nfLaw dRes _ hin x hx)
  rw [hskip x _ _ hx'.2.1, hnext]
  rfl
theorem exitB (h : List (Res w)) (hh : h.length = q.B) (hcn : cnB c0 h + 1 < 2 ^ w * 2 ^ w)
    (F : ℕ) :
    (gM P D Cm Sm ctl0).run O (1 + F) (stB q r0 c0 m h).1 (stB q r0 c0 m h).2 =
      (gM P D Cm Sm ctl0).run O F (exB q r0 c0 m h).1 (exB q r0 c0 m h).2 := by
  unfold stB exB
  simp only
  rw [hh]
  set z := Word.zero w
  set cn := cnB c0 h
  set r := baseB r0 h
  have hBv : (wd w q.B).val = q.B := Nat.mod_eq_of_lt (by omega)
  have hP0 := hph (aS r q.p0 q.B z z z z cn) (Or.inl (pcv_aS hw q.p0 hpc.1 _ _ _ _ _ _ _))
  have e : ctl0 (aS r q.p0 q.B z z z z cn) =
      .sample 1 Nat.one_pos (fun _ => setT (aS r q.p0 q.B z z z z cn) q.pe 0 z z z z) := by
    rw [hP0.2]; unfold ctlBL
    simp only [pcv_aS hw q.p0 hpc.1, (aS_get _ _ _ _ _ _ _ _).2.1, hBv, eq_self_iff_true, if_true,
      lt_irrefl, if_false]
    rfl
  have d := stepS (Cm := Cm) (Sm := Sm) O hw hD r q.p0 q.B z z z z cn (memF q 0 m h) q.pe 0
    hpc.2.2.2.1 hpc.2.2.2.2.2.2.2 hP0.1 hcn z z z z e
  rw [run_det d]
  conv_rhs => rw [← PMF.map_id ((gM P D Cm Sm ctl0).run O F _ _)]
  congr 1; funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
theorem binLoop (hR0 : R []) (F : ℕ)
    (hfin : ∀ p ∈ (loopLaw (κB q O m) (τB q) q.B []).support,
      cnB c0 p.1 + 1 < 2 ^ w * 2 ^ w ∧
      none ∉ ((gM P D Cm Sm ctl0).run O F (exB q r0 c0 m p.1).1 (exB q r0 c0 m p.1).2).support) :
    (gM P D Cm Sm ctl0).run O (q.B * fuB q + (1 + F))
        (aS r0 q.p0 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) c0) m =
      (loopLaw (κB q O m) (τB q) q.B []).bind fun p =>
        ((gM P D Cm Sm ctl0).run O F (exB q r0 c0 m p.1).1 (exB q r0 c0 m p.1).2).map
          (Machine.appendOut p.2) := by
  have hL : ∀ p ∈ (loopLaw (κB q O m) (τB q) q.B []).support, p.1.length = q.B := fun p hp => by
    rw [loopLaw_length _ _ _ _ p hp]; simp
  have hRc : ∀ h x, (R h ∨ q.B ≤ h.length) → x ∈ (κB q O m h).support →
      (R (h ++ [x]) ∨ q.B ≤ (h ++ [x]).length) := by
    intro h x hRh hx
    by_cases hh : h.length < q.B
    · have hR' : R h := hRh.resolve_right (by omega)
      obtain ⟨hin, -, hx'⟩ := hRin h hR' hh
      exact Or.inl (hx' x (mem_nfLaw dRes _ hin x hx)).2.2
    · right; simp; omega
  have := run_loop_nfR (gM P D Cm Sm ctl0) O (stB q r0 c0 m) (κB q O m) (τB q) (fuB q) q.B
    (fun h => R h ∨ q.B ≤ h.length) hRc
    (fun h F hR hh hnf' => iterB O q hw hpc hP hD hph hsel hBw hCw r0 c0 m R hRin h
      (hR.resolve_right (by omega)) hh F hnf')
    q.B [] (1 + F) (Or.inl hR0) (by simp) (fun p hp => by
      rw [exitB O q hw hpc hP hD hph hsel hBw hCw r0 c0 m R hRin p.1 (hL p hp) (hfin p hp).1]
      exact (hfin p hp).2)
  have h0 : stB q r0 c0 m [] = (aS r0 q.p0 0 (Word.zero w) (Word.zero w) (Word.zero w)
      (Word.zero w) c0, m) := by simp [stB, baseB, cnB, memF]
  rw [h0] at this
  rw [this]
  refine bcs' _ _ _ fun p hp => ?_
  rw [exitB O q hw hpc hP hD hph hsel hBw hCw r0 c0 m R hRin p.1 (hL p hp) (hfin p hp).1]
end loop
end CombX.BuildPh
end
section
set_option autoImplicit false
namespace CombX.CopyORP
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
theorem cpGate_apply (s d : ℕ) (h : s ≠ d) (mem : ℕ → Word w) (ρ : Fin (cpGate (w := w) s d h).m) :
    (cpGate (w := w) s d h).apply mem ρ = Function.update mem d (mem s) := by
  funext a
  by_cases had : a = d
  · subst had
    rw [Function.update_self]
    exact gate_apply_addr (cpGate (w := w) s a h) mem ρ ⟨1, show 1 < 2 by norm_num⟩
  · rw [Function.update_of_ne had]
    by_cases has : a = s
    · subst has
      exact gate_apply_addr (cpGate (w := w) a d h) mem ρ ⟨0, show 0 < 2 by norm_num⟩
    · apply gate_apply_of_not_mem
      intro i hi
      fin_cases i
      · exact has (by simpa [cpGate] using hi.symm)
      · exact had (by simpa [cpGate] using hi.symm)
theorem cpL_eq (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (l : List ℕ) :
    cpL (w := w) src dst h l = l.map fun i => cpGate (src i) (dst i) (h i) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [cpL, ih]
theorem cpL_other (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) :
    ∀ (l : List ℕ) (t : (cpL (w := w) src dst h l).Tape) (mem : ℕ → Word w) (a : ℕ),
      (∀ i ∈ l, dst i ≠ a) → Circuit.run (cpL src dst h l) t mem a = mem a
  | [], _, _, _, _ => rfl
  | i :: l, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cpL src dst h l) t ((cpGate (src i) (dst i) (h i)).apply mem ρ) a = _
      rw [cpL_other src dst h l t _ a (fun j hj => ha j (by simp [hj])), cpGate_apply,
        Function.update_of_ne (ha i (by simp)).symm]
theorem cpL_dst (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) :
    ∀ (l : List ℕ), l.Nodup → (∀ i ∈ l, ∀ j ∈ l, dst i ≠ src j) →
      (∀ i ∈ l, ∀ j ∈ l, dst i = dst j → i = j) →
      ∀ (t : (cpL (w := w) src dst h l).Tape) (mem : ℕ → Word w) (i : ℕ), i ∈ l →
        Circuit.run (cpL src dst h l) t mem (dst i) = mem (src i)
  | [], _, _, _, _, _, _, hi => by simp at hi
  | i0 :: l, hnd, hds, hinj, t, mem, i, hi => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cpL src dst h l) t ((cpGate (src i0) (dst i0) (h i0)).apply mem ρ) (dst i) = _
      rw [cpGate_apply]
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hi with rfl | hi'
      · rw [cpL_other src dst h l t _ _ (fun j hj e => hnd'.1 (by
          rw [hinj j (by simp [hj]) i (by simp) e] at hj; exact hj)), Function.update_self]
      · rw [cpL_dst src dst h l hnd'.2 (fun a ha b hb => hds a (by simp [ha]) b (by simp [hb]))
          (fun a ha b hb => hinj a (by simp [ha]) b (by simp [hb])) t _ i hi',
          Function.update_of_ne (hds i0 (by simp) i (by simp [hi'])).symm]
theorem cpC_run (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ)
    (hds : ∀ i < N, ∀ j < N, dst i ≠ src j) (hinj : ∀ i < N, ∀ j < N, dst i = dst j → i = j)
    (t : (cpC (w := w) src dst h N).Tape) (mem : ℕ → Word w) :
    (∀ i < N, Circuit.run (cpC src dst h N) t mem (dst i) = mem (src i)) ∧
    (∀ a, (∀ i < N, dst i ≠ a) → Circuit.run (cpC src dst h N) t mem a = mem a) :=
  ⟨fun i hi => cpL_dst src dst h _ (List.nodup_range) (fun a ha b hb => hds a (by simpa using ha)
      b (by simpa using hb)) (fun a ha b hb => hinj a (by simpa using ha) b (by simpa using hb)) t
      mem i (by simpa using hi),
   fun a ha => cpL_other src dst h _ t mem a (fun i hi => ha i (by simpa using hi))⟩
theorem cpC_cost (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) :
    (cpC (w := w) src dst h N).cost = 2 * N := by
  simp [cpC, cpL_eq, Circuit.cost, cpGate, Function.comp_def, List.sum_replicate, mul_comm]
theorem cpC_length (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) :
    (cpC (w := w) src dst h N).length = N := by
  simp [cpC, cpL_eq]
theorem cpC_det (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) :
    (cpC (w := w) src dst h N).Deterministic := by
  intro g hg; simp only [cpC, cpL_eq, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; rfl
theorem cpC_arity (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) :
    (cpC (w := w) src dst h N).MaxArity 2 := by
  intro g hg; simp only [cpC, cpL_eq, List.mem_map] at hg; obtain ⟨i, -, rfl⟩ := hg; exact le_rfl
theorem cpC_addr (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ) :
    ∀ g ∈ cpC (w := w) src dst h N, ∀ k, ∃ i < N, g.addr k = src i ∨ g.addr k = dst i := by
  intro g hg k
  simp only [cpC, cpL_eq, List.mem_map, List.mem_range] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  refine ⟨i, hi, ?_⟩
  fin_cases k
  · left; rfl
  · right; rfl
end CombX.CopyORP
end
section
set_option autoImplicit false
namespace CombX.StashPh
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.CopyORP SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
theorem cpC_run_eq (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ)
    (hds : ∀ i < N, ∀ j < N, dst i ≠ src j) (hinj : ∀ i < N, ∀ j < N, dst i = dst j → i = j)
    (t : (cpC (w := w) src dst h N).Tape) (V : ℕ → Word w) :
    Circuit.run (cpC src dst h N) t V = cpOut src dst N V := by
  classical
  obtain ⟨h1, h2⟩ := cpC_run src dst h N hds hinj t V
  funext a
  unfold cpOut
  split_ifs with hx
  · obtain ⟨hlt, heq⟩ := Nat.find_spec hx
    calc Circuit.run (cpC src dst h N) t V a
        = Circuit.run (cpC src dst h N) t V (dst (Nat.find hx)) := by rw [heq]
      _ = V (src (Nat.find hx)) := h1 _ hlt
  · exact h2 a (fun i hi e => hx ⟨i, hi, e⟩)
section phase
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (hw : 16 ≤ w) (hP : CtlDep P)
  (cl : CallS w) (hC : cl.C < 2 ^ w * 2 ^ w)
  (pc pc1 pc2 : ℕ) (hret : ∀ x, cl.ret x = setPc x pc2)
  (r0 : Regs w 990) (q : ℕ) (f k b c : Word w) (cn : ℕ) (hcn : cn < 2 ^ w * 2 ^ w)
  (f2 : ℕ) (mem : Mem w)
  (hPr : P (aS r0 pc q f k b c cn) = none)
  (hc : ctl0 (aS r0 pc q f k b c cn) =
    .sample 1 Nat.one_pos (fun _ => winS (aS r0 pc q f k b c cn) (fun _ => Word.zero w) pc1))
  (hD : D (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = false)
include hw hP hC hret hcn hPr hc hD
theorem cpPh (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (N : ℕ)
    (hds : ∀ i < N, ∀ j < N, dst i ≠ src j) (hinj : ∀ i < N, ∀ j < N, dst i = dst j → i = j)
    (hM : cl.M = embedR (cpC src dst h N)) (hlen : N < 2 ^ w * 2 ^ w)
    (hsd : ∀ i < N, src i < cl.Sp ∧ dst i < cl.Sp)
    (hPs : P (aS (ext r0 (fun _ => Word.zero w : Regs w 960)) pc1 q f k b c cn) = some cl)
    (hbud : cn + 2 * (2 * N) ≤ cl.C)
    (hnf : none ∉ ((gM P D Cm Sm ctl0).run O f2
      (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) N)) pc2 q f k b c (cn + 2 * (2 * N)))
      (merge cl.base cl.Sp mem (cpOut src dst N (view cl.base cl.Sp mem)))).support) :
    (gM P D Cm Sm ctl0).run O (1 + ((2 * (2 * N) + 2 * N + 1) + 1 + f2)) (aS r0 pc q f k b c cn)
        mem =
      ((gM P D Cm Sm ctl0).run O f2
        (aS (ext r0 (setIdx (fun _ => Word.zero w : Regs w 960) N)) pc2 q f k b c (cn + 2 * (2 * N)))
        (merge cl.base cl.Sp mem (cpOut src dst N (view cl.base cl.Sp mem)))).map
        (Machine.appendOut (relT cl.base (circTrace (cpC (w := w) src dst h N)))) := by
  have hcost := cpC_cost (w := w) src dst h N
  have hL := cpC_length (w := w) src dst h N
  have hk : (cpC (w := w) src dst h N).MaxArity 512 := fun g hg =>
    (cpC_arity src dst h N g hg).trans (by norm_num)
  have hm : (cpC (w := w) src dst h N).MaxSample (2 ^ w) := fun g hg => by
    rw [cpC_det src dst h N g hg]; exact Nat.one_le_two_pow
  have h2k : ∀ g ∈ cpC (w := w) src dst h N, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := cpC_arity src dst h N g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hadr : ∀ g ∈ cpC (w := w) src dst h N, ∀ i, g.addr i < cl.Sp := fun g hg i => by
    obtain ⟨j, hj, e | e⟩ := cpC_addr src dst h N g hg i
    · rw [e]; exact (hsd j hj).1
    · rw [e]; exact (hsd j hj).2
  have hrun : ∀ t, (cpC (w := w) src dst h N).run t (view cl.base cl.Sp mem) =
      cpOut src dst N (view cl.base cl.Sp mem) := fun t => cpC_run_eq src dst h N hds hinj t _
  have := circPh O hP cl hC (cpC src dst h N) hM (by rw [hL]; exact hlen) hk hm h2k hadr pc pc1
    pc2 hret r0 q f k b c cn hcn f2 mem hPr hc hD hPs (by rw [hcost]; exact hbud)
    (fun t => by rw [hrun t, hcost, hL]; exact hnf)
  rw [hcost, hL] at this
  rw [this]
  simp_rw [hrun]
  exact PMF.bind_const _ _
end phase
end CombX.StashPh
end
section
set_option autoImplicit false
namespace CombX.BuildG
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
theorem sA_eq (r : Regs w 990) (pc cn : ℕ) :
    sA r pc cn = aS r pc 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn := rfl
theorem map_appendOut_some (t : Trace) (μ : PMF (R3 w)) :
    (μ.map some).map (Machine.appendOut t) = (μ.map (addT t)).map some := by
  rw [PMF.map_comp, PMF.map_comp]; rfl
theorem bind_map_some {α : Type*} (ν : PMF α) (Λ : α → PMF (R3 w)) (t : α → Trace) :
    (ν.bind fun x => ((Λ x).map some).map (Machine.appendOut (t x))) =
      (ν.bind fun x => (Λ x).map (addT (t x))).map some := by
  rw [PMF.map_bind]; congr 1; funext x; exact map_appendOut_some _ _
theorem none_nmem_map_some (μ : PMF (R3 w)) : none ∉ (μ.map some).support := by
  rw [PMF.support_map]; rintro ⟨x, -, hx⟩; cases hx
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (g : BG w) (hc : BCtl g P ctl0 Cm Sm)
  (hg : BGOK g)
theorem pcv_sA (hw : 16 ≤ w) (r : Regs w 990) (pc cn : ℕ) (hpc : pc < 65536) :
    pcv (sA r pc cn) = pc :=
  aS_pcv hw _ _ _ _ _ _ _ _ hpc
theorem dn_of_pcv (s : Regs w 990) (h : pcv s ≠ 0) : dn s = false := by
  simp [dn, h]
theorem writeRecs_hi {s n : ℕ} (V : ℕ → Word w) (y : Fin n → OblivCircuit.Rec w s) (a : ℕ)
    (ha : s * n ≤ a) : writeRecs V 0 y a = V a := by
  unfold writeRecs; rw [dif_neg (by omega)]
theorem mO_frame (b Sp m : ℕ) (mem : Mem w) (π : Equiv.Perm (Fin m)) (a : ℕ)
    (ha : a < b ∨ b + 3 * m ≤ a) : mO b Sp m mem π a = mem a := by
  unfold mO merge
  split_ifs with h
  · rw [writeRecs_hi _ _ _ (by omega)]; simp only [view]; rw [if_pos (by omega)]; congr 1; omega
  · rfl
theorem cpOut_other (src dst : ℕ → ℕ) (N : ℕ) (V : ℕ → Word w) (a : ℕ)
    (ha : ∀ i < N, dst i ≠ a) : cpOut src dst N V a = V a := by
  unfold cpOut; rw [dif_neg]; rintro ⟨i, hi, he⟩; exact ha i hi he
theorem mCp_frame (src dst : ℕ → ℕ) (N b Sp : ℕ) (mem : Mem w) (a : ℕ)
    (ha : ∀ i < N, b + dst i ≠ a) : mCp src dst N b Sp mem a = mem a := by
  unfold mCp merge
  split_ifs with h
  · rw [cpOut_other _ _ _ _ _ (fun i hi he => ha i hi (by omega))]
    simp only [view]; rw [if_pos (by omega)]; congr 1; omega
  · rfl
include hg in
theorem zr_binA : g.zA + bsz g.m ≤ g.q.binA := by
  have := hg.hW0; simp only [RL.binA]; omega
theorem binA_ovA (g : BG w) : g.q.binA ≤ g.q.ovA := by simp only [RL.ovA, RL.scr]; omega
theorem ovA_bC (g : BG w) : g.q.ovA ≤ g.bC := by simp only [BG.bC]; omega
theorem mA_hi (q : RL) (β : ℕ → ℕ) (mem0 : Mem w) (a : ℕ) (ha : q.top ≤ a) :
    mA q.qA β mem0 q.n a = mem0 a := by
  unfold mA
  simp only [RL.top, RL.ovA, RL.scr, RL.binA] at ha
  rw [if_neg (by simp only [RL.qA, RL.βA]; omega), if_neg (by simp only [RL.qA, RL.rkA]; omega),
    if_neg (by simp only [RL.qA, RL.cntA]; omega)]
theorem bAd_lt (q : CombX.RouteB.RB) (b r i : ℕ) (hb : b < q.B) (hi : i < 3) (hst : 3 * q.μ ≤ q.st)
    (hscr : q.scr = q.binA + q.st * q.B) : CombX.RouteB.bAd q b r + i < q.scr + 3 := by
  unfold CombX.RouteB.bAd
  split_ifs with hr
  · have h1 : q.st * b + q.st ≤ q.st * q.B := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
    omega
  · omega
end tails
end CombX.BuildG
end
section
set_option autoImplicit false
namespace CombX.PileIn
open OblivRAM OblivHT CombX.Compact PerfORAM
open OblivCircuit (Rec readRecs)
variable {w : ℕ}
theorem decElem_encElem (hw : 1 ≤ w) (e : Elem w) : decElem (encElem e) = e := by
  rcases e with _ | ⟨k, v⟩
  · unfold decElem encElem
    rw [if_neg]
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    omega
  · simp [decElem, encElem]
end CombX.PileIn
end
section
set_option autoImplicit false
namespace CombX.PreSub
open OblivRAM OblivHT CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PileIn PerfORAM
open OblivCircuit (Rec readRecs)
variable {w : ℕ}
theorem mRt_hi (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (mem0 : Mem w)
    (t : List ℕ) (ht : t.length = g.q.B) (a : ℕ) (ha : g.q.top ≤ a) :
    mRt g.q β mem0 t a = mem0 a := by
  have hst := hg.hst
  unfold mRt
  have eo : g.q.qB.ovA = g.q.ovA := rfl
  have es : g.q.qB.scr = g.q.scr := rfl
  simp only [RL.top] at ha
  rw [CombX.RouteC.mB_stable _ _ a 0 g.q.n (Nat.zero_le _) (fun p' _ hp' i hi => by
    have hb := CombX.RouteAll.bv_eq g.q β mem0 t hg.hnw hβ hg.hBw p' hp'
    have hbB := hβ p'
    refine ⟨by rw [eo]; omega, ?_⟩
    rw [hb]
    have := bAd_lt g.q.qB (β p') (CombX.RouteB.rv g.q.qB (mR g.q β mem0 t) p')
      i hbB hi hst rfl
    rw [es] at this
    simp only [RL.ovA] at ha; omega)]
  show mR g.q β mem0 t a = mem0 a
  unfold mR
  rw [CombX.Samp.memL_frame _ _ _ _ (Or.inr (by
    simp only [RL.qS, RL.LA, ht]; simp only [RL.ovA, RL.scr, RL.binA] at ha
    nlinarith [Nat.zero_le (g.q.st * g.q.B)]))]
  exact mA_hi _ _ _ _ (by simp only [RL.top]; omega)
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (π : Equiv.Perm (Fin g.q.n)) (t : List ℕ) (ht : t.length = g.q.B) (hK : ∀ x ∈ t, x < 2 ^ w)
theorem pileI_distinct {n : ℕ} (N : ℕ) (hN : N ≤ n) (e : Fin n → Elem w) (he : DistinctKeys e) :
    DistinctKeys (pileI N hN e) := by
  intro i j k v v' hi hj
  have := he _ _ k v v' hi hj
  have h2 := (σTC w n (mks (fun p => encElem (e p)))).injective this
  exact Fin.ext (by simpa using congrArg Fin.val h2)
theorem ovE_distinct (μ : ℕ) (L β : ℕ → ℕ) {n : ℕ} (I : Fin n → Elem w) (hI : DistinctKeys I) :
    DistinctKeys (ovE μ L β I) := by
  intro i j k v v' hi hj
  unfold ovE at hi hj
  split_ifs at hi hj
  exact hI i j k v v' hi hj
end CombX.PreSub
end
section
set_option autoImplicit false
namespace CombX.Canon
open OblivCircuit PerfORAM PerfORAM.Circ CombX.CopyORP CombX.StashPh
open OblivHT (encElem decElem)
variable {w : ℕ}
def cnOut (d N : ℕ) (V : ℕ → Word w) : ℕ → Word w := fun x =>
  if h : d ≤ x ∧ x < d + 3 * N then
    canR (fun c => V (d + 3 * ((x - d) / 3) + c.val)) ⟨(x - d) % 3, Nat.mod_lt _ (by norm_num)⟩
  else V x
def cnUpd (d : ℕ) (l : List ℕ) (V : ℕ → Word w) : ℕ → Word w := fun x =>
  if h : d ≤ x ∧ (x - d) / 3 ∈ l then
    canR (fun c => V (d + 3 * ((x - d) / 3) + c.val)) ⟨(x - d) % 3, Nat.mod_lt _ (by norm_num)⟩
  else V x
theorem cnGate_apply (a : ℕ) (mem : ℕ → Word w) (ρ : Fin (cnGate (w := w) a).m) :
    (cnGate (w := w) a).apply mem ρ = cnUpd a [0] mem := by
  funext x
  unfold cnUpd
  by_cases hx : a ≤ x ∧ x < a + 3
  · obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 3, x = a + i0.val := ⟨⟨x - a, by omega⟩, by simp; omega⟩
    subst hi0
    have hq : (a + i0.val - a) / 3 = 0 := by omega
    rw [dif_pos ⟨by omega, by rw [hq]; simp⟩]
    have hi : a + i0.val = (cnGate (w := w) a).addr i0 := by fin_cases i0 <;> rfl
    conv_lhs => rw [hi]
    refine (gate_apply_addr (cnGate (w := w) a) mem ρ i0).trans ?_
    show canR (fun j => mem ((cnGate (w := w) a).addr j)) i0 = _
    congr 1
    · funext c; rw [hq]; fin_cases c <;> simp [cnGate]
    · ext; simp only; omega
  · rw [dif_neg (by
      rintro ⟨h1, h2⟩
      simp only [List.mem_singleton] at h2
      omega)]
    apply gate_apply_of_not_mem
    intro i hi
    fin_cases i <;> simp [cnGate] at hi <;> omega
theorem cnL_eq (d : ℕ) (l : List ℕ) : cnL (w := w) d l = l.map fun j => cnGate (d + 3 * j) := by
  induction l with
  | nil => rfl
  | cons j l ih => simp [cnL, ih]
theorem cnL_run (d : ℕ) : ∀ (l : List ℕ), l.Nodup → ∀ (t : (cnL (w := w) d l).Tape)
    (V : ℕ → Word w), Circuit.run (cnL d l) t V = cnUpd d l V
  | [], _, _, V => by
      funext x; unfold cnUpd; rw [dif_neg (by simp)]; rfl
  | j :: l, hnd, t, V => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cnL d l) t ((cnGate (d + 3 * j)).apply V ρ) = _
      have hnd' := List.nodup_cons.mp hnd
      rw [cnL_run d l hnd'.2 t, cnGate_apply]
      funext x
      unfold cnUpd
      by_cases hl : d ≤ x ∧ (x - d) / 3 ∈ l
      · rw [dif_pos hl, dif_pos ⟨hl.1, List.mem_cons_of_mem _ hl.2⟩]
        have hne : (x - d) / 3 ≠ j := fun e => hnd'.1 (e ▸ hl.2)
        congr 1
        funext c
        have := c.2
        rw [dif_neg]
        rintro ⟨h1, h2⟩
        simp only [List.mem_singleton] at h2
        omega
      · rw [dif_neg hl]
        by_cases hj : d ≤ x ∧ (x - d) / 3 = j
        · have h1 : d + 3 * j ≤ x := by omega
          have h2 : (x - (d + 3 * j)) / 3 = 0 := by omega
          rw [dif_pos (show d + 3 * j ≤ x ∧ (x - (d + 3 * j)) / 3 ∈ [0] from ⟨h1, by rw [h2]; simp⟩),
            dif_pos (show d ≤ x ∧ (x - d) / 3 ∈ j :: l from ⟨hj.1, by simp [hj.2]⟩)]
          congr 1
          · funext c; congr 1; omega
          · ext; simp only; omega
        · rw [dif_neg (show ¬ (d ≤ x ∧ (x - d) / 3 ∈ j :: l) by
            rintro ⟨h1, h2⟩
            rcases List.mem_cons.mp h2 with h | h
            · exact hj ⟨h1, h⟩
            · exact hl ⟨h1, h⟩), dif_neg (show ¬ (d + 3 * j ≤ x ∧ (x - (d + 3 * j)) / 3 ∈ [0]) by
            rintro ⟨h1, h2⟩
            simp only [List.mem_singleton] at h2
            omega)]
theorem cnC_run_eq (d N : ℕ) (t : (cnC (w := w) d N).Tape) (V : ℕ → Word w) :
    Circuit.run (cnC d N) t V = cnOut d N V := by
  show Circuit.run (cnL d (List.range N)) t V = _
  rw [cnL_run d _ List.nodup_range t V]
  funext x
  unfold cnUpd cnOut
  by_cases h : d ≤ x ∧ x < d + 3 * N
  · rw [dif_pos ⟨h.1, by simp; omega⟩, dif_pos h]
  · rw [dif_neg (by rintro ⟨h1, h2⟩; simp at h2; omega), dif_neg h]
theorem run_append_ex : ∀ (c₁ c₂ : Circuit (Word w)) (t : (c₁ ++ c₂).Tape) (V : ℕ → Word w),
    ∃ (t₁ : c₁.Tape) (t₂ : c₂.Tape), Circuit.run (c₁ ++ c₂) t V = Circuit.run c₂ t₂ (Circuit.run c₁ t₁ V)
  | [], _, t, V => ⟨PUnit.unit, t, rfl⟩
  | g :: c₁, c₂, t, V => by
      obtain ⟨ρ, t⟩ := t
      obtain ⟨t₁, t₂, h⟩ := run_append_ex c₁ c₂ t (g.apply V ρ)
      exact ⟨(ρ, t₁), t₂, h⟩
theorem cpK_run_eq (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ)
    (hds : ∀ i < NA, ∀ j < NA, dst i ≠ src j) (hinj : ∀ i < NA, ∀ j < NA, dst i = dst j → i = j)
    (t : (cpK (w := w) src dst h NA d N).Tape) (V : ℕ → Word w) :
    Circuit.run (cpK src dst h NA d N) t V = cnOut d N (cpOut src dst NA V) := by
  obtain ⟨t₁, t₂, e⟩ := run_append_ex (cpC (w := w) src dst h NA) (cnC d N) t V
  show Circuit.run (cpC (w := w) src dst h NA ++ cnC d N) t V = _
  rw [e, cpC_run_eq src dst h NA hds hinj, cnC_run_eq]
theorem cnC_cost (d N : ℕ) : (cnC (w := w) d N).cost = 3 * N := by
  simp [cnC, cnL_eq, Circuit.cost, cnGate, Function.comp_def, List.sum_replicate, mul_comm]
theorem cnC_length (d N : ℕ) : (cnC (w := w) d N).length = N := by simp [cnC, cnL_eq]
theorem cpK_cost (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ) :
    (cpK (w := w) src dst h NA d N).cost = 2 * NA + 3 * N := by
  have h1 := cpC_cost (w := w) src dst h NA
  have h2 := cnC_cost (w := w) d N
  simp only [Circuit.cost] at h1 h2 ⊢
  rw [cpK, List.map_append, List.sum_append, h1, h2]
theorem cpK_length (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ) :
    (cpK (w := w) src dst h NA d N).length = NA + N := by
  rw [cpK, List.length_append, cpC_length, cnC_length]
theorem cpK_arity (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ) :
    (cpK (w := w) src dst h NA d N).MaxArity 3 := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · exact (cpC_arity src dst h NA g hg).trans (by norm_num)
  · simp only [cnC, cnL_eq, List.mem_map] at hg
    obtain ⟨j, -, rfl⟩ := hg; exact le_rfl
theorem cpK_sample (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N : ℕ) :
    (cpK (w := w) src dst h NA d N).MaxSample (2 ^ w) := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rw [cpC_det src dst h NA g hg]; exact Nat.one_le_two_pow
  · simp only [cnC, cnL_eq, List.mem_map] at hg
    obtain ⟨j, -, rfl⟩ := hg; exact Nat.one_le_two_pow
theorem cpK_addr (src dst : ℕ → ℕ) (h : ∀ i, src i ≠ dst i) (NA d N Sp : ℕ)
    (hsd : ∀ i < NA, src i < Sp ∧ dst i < Sp) (hd : d + 3 * N ≤ Sp) :
    ∀ g ∈ cpK (w := w) src dst h NA d N, ∀ k, g.addr k < Sp := by
  intro g hg k
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨j, hj, e | e⟩ := cpC_addr src dst h NA g hg k
    · rw [e]; exact (hsd j hj).1
    · rw [e]; exact (hsd j hj).2
  · simp only [cnC, cnL_eq, List.mem_map, List.mem_range] at hg
    obtain ⟨j, hj, rfl⟩ := hg
    fin_cases k <;> simp [cnGate] <;> omega
theorem cnOut_other (d N : ℕ) (V : ℕ → Word w) (x : ℕ) (hx : ¬ (d ≤ x ∧ x < d + 3 * N)) :
    cnOut d N V x = V x := by
  unfold cnOut; rw [dif_neg hx]
theorem cnOut_rec (d N : ℕ) (V : ℕ → Word w) (j : ℕ) (hj : j < N) (c : Fin 3) :
    cnOut d N V (d + 3 * j + c.val) = encElem (decElem fun c' => V (d + 3 * j + c'.val)) c := by
  have := c.2
  unfold cnOut
  rw [dif_pos ⟨by omega, by omega⟩]
  have h1 : (d + 3 * j + c.val - d) / 3 = j := by omega
  have h2 : (d + 3 * j + c.val - d) % 3 = c.val := by omega
  simp only [h1, h2, canR]
end CombX.Canon
end
section
set_option autoImplicit false
namespace CombX.ExtG
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
theorem zx_merge (e : EG w) (b Sp : ℕ) (hb : b + Sp ≤ e.XA) (mem mi : Mem w) (hz : ZX e mem) :
    ZX e (merge b Sp mem mi) := by
  intro a h1 h2; unfold merge; rw [if_neg (by omega)]; exact hz a h1 h2
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (e : EG w) (hc : ECtl e P ctl0)
  (he : EGOK e)
noncomputable def Λ370 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  PMF.pure (setCnt (fin (sA r 370 cn)) 0, mem, [])
include hc in
theorem t370 (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    (gM P dn Cm Sm ctl0).run O 2 (sA r 370 cn) mem = (Λ370 r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 370 cn (by norm_num)
  have hsel : selE e (sA r 370 cn) = none := by simp [selE, hpc]
  have hPx : P (sA r 370 cn) = none := by rw [hc.sel _ (by omega) (by omega), hsel]
  have hcx : ctl0 (sA r 370 cn) = .sample 1 Nat.one_pos (fun _ => fin (sA r 370 cn)) := by
    rw [hc.ctl _ (by omega) (by omega) hsel]; simp [ctlE, hpc]
  have hst : (gM P dn Cm Sm ctl0).step (sA r 370 cn) =
      .sample 1 Nat.one_pos (fun _ => setCnt (fin (sA r 370 cn)) 0) := by
    rw [gstep _ hPx, hcx]; simp [guardOp, fixS, dn_fin hw]
  rw [show 2 = 1 + 1 from rfl, run_succ_skip _ _ _ _ _ hst]
  have hz : dn (setCnt (fin (sA r 370 cn)) 0) = true := by rw [dn_setCnt, dn_fin hw]
  rw [run_succ_halt _ _ _ _ _ (by rw [gstep _ (hc.halt _ hz).1, (hc.halt _ hz).2]; rfl)]
  simp [Λ370, PMF.pure_map]
noncomputable def Λ360 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (Λ370 (ext r (setIdx (fun _ => Word.zero w : Regs w 960) e.NO)) (cn + 2 * (2 * e.NO))
    (mCp e.srcO e.dstO e.NO 0 e.SpO mem)).map
    (addT (relT 0 (circTrace (cpC (w := w) e.srcO e.dstO e.hO e.NO))))
include hc he in
theorem t360 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hb : cn + 2 * (2 * e.NO) ≤ e.g.C) :
    (gM P dn Cm Sm ctl0).run O (F360 e) (sA r 360 cn) mem = (Λ360 e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 360 cn (by norm_num)
  have hsel : selE e (sA r 360 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 361 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have ht := t370 (Cm := Cm) (Sm := Sm) O e hc (ext r (setIdx (fun _ => Word.zero w : Regs w 960) e.NO))
    (cn + 2 * (2 * e.NO)) (mCp e.srcO e.dstO e.NO 0 e.SpO mem)
  have ee := cpPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (hw := hw)
    (hP := hc.hP) (cl := e.cOut) (hC := he.hC) (pc := 360) (pc1 := 361) (pc2 := 370)
    (hret := fun _ => rfl) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := he.hC; omega)
    (f2 := 2) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (src := e.srcO) (dst := e.dstO) (h := e.hO) (N := e.NO) (hds := he.hdsO) (hinj := he.hinjO)
    (hM := rfl) (hlen := he.hNO) (hsd := he.hsdO)
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hbud := hb)
    (hnf := by
      show none ∉ ((gM P dn Cm Sm ctl0).run O 2
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) e.NO)) 370 (cn + 2 * (2 * e.NO)))
        (mCp e.srcO e.dstO e.NO 0 e.SpO mem)).support
      rw [ht]; exact none_nmem_map_some _)
  rw [show aS r 360 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 360 cn
    from rfl] at ee
  rw [F360, ee]
  show ((gM P dn Cm Sm ctl0).run O 2
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) e.NO)) 370 (cn + 2 * (2 * e.NO)))
        (mCp e.srcO e.dstO e.NO 0 e.SpO mem)).map
      (Machine.appendOut (relT 0 (circTrace (cpC (w := w) e.srcO e.dstO e.hO e.NO)))) = _
  rw [ht, map_appendOut_some]; rfl
noncomputable def mRD (e : EG w) (mem : Mem w) (t : Circuit.Tape (ccRD w e.g.q.n)) : Mem w :=
  merge e.XA e.SpX mem (Circuit.run (ccRD w e.g.q.n) t (view e.XA e.SpX mem))
noncomputable def Λ350 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).bind fun t =>
    (Λ360 e (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccRD w e.g.q.n).length))
      (cn + KRE e) (mRD e mem t)).map (addT (relT e.XA (circTrace (ccRD w e.g.q.n))))
include hc he in
theorem t350 (r : Regs w 990) (cn : ℕ) (mem : Mem w)
    (hb : cn + KRE e + 2 * (2 * e.NO) ≤ e.g.C) :
    (gM P dn Cm Sm ctl0).run O (F350 e) (sA r 350 cn) mem = (Λ350 e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 350 cn (by norm_num)
  have hsel : selE e (sA r 350 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 351 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  unfold KRE at hb
  have hk : (ccRD w e.g.q.n).MaxArity 512 := fun g hg =>
    (placeC_arity (cRD_arity w e.g.q.n) (by norm_num) 3 e.g.q.n g hg).trans (by norm_num)
  have hm : (ccRD w e.g.q.n).MaxSample (2 ^ w) :=
    placeC_sample (cRD_sample w e.g.q.n) Nat.one_le_two_pow 3 e.g.q.n
  have h2k : ∀ g ∈ ccRD w e.g.q.n, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := hk g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hadr : ∀ g ∈ ccRD w e.g.q.n, ∀ i, g.addr i < e.cRE.Sp := fun g hg i => by
    have := placeC_addr (cRD w e.g.q.n) 3 e.g.q.n g hg i; have := he.hSpR
    simp only [EG.cRE]; omega
  have ht : ∀ t : Circuit.Tape (ccRD w e.g.q.n),
      (gM P dn Cm Sm ctl0).run O (F360 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccRD w e.g.q.n).length)) 360
          (cn + 2 * (ccRD w e.g.q.n).cost)) (mRD e mem t) =
      (Λ360 e (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccRD w e.g.q.n).length))
        (cn + 2 * (ccRD w e.g.q.n).cost) (mRD e mem t)).map some :=
    fun t => t360 (Cm := Cm) (Sm := Sm) O e hc he _ _ _ (by omega)
  have ee := circPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := e.cRE) (hC := he.hC) (cc := ccRD w e.g.q.n) (hM := rfl) (hlen := he.hlR)
    (hk := hk) (hm := hm) (h2k := h2k) (hadr := hadr) (pc := 350) (pc1 := 351) (pc2 := 360)
    (hret := fun _ => rfl) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := he.hC; omega)
    (f2 := F360 e) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hbud := by show cn + 2 * (ccRD w e.g.q.n).cost ≤ e.g.C; omega)
    (hnf := fun t => by
      show none ∉ ((gM P dn Cm Sm ctl0).run O (F360 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccRD w e.g.q.n).length)) 360
          (cn + 2 * (ccRD w e.g.q.n).cost)) (mRD e mem t)).support
      rw [ht t]; exact none_nmem_map_some _)
  rw [show aS r 350 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 350 cn
    from rfl] at ee
  rw [F350, ee]
  show ((PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).bind fun t =>
      ((gM P dn Cm Sm ctl0).run O (F360 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccRD w e.g.q.n).length)) 360
          (cn + 2 * (ccRD w e.g.q.n).cost)) (mRD e mem t)).map
      (Machine.appendOut (relT e.XA (circTrace (ccRD w e.g.q.n))))) = _
  simp only [ht]
  rw [bind_map_some]; rfl
noncomputable def mTE (e : EG w) (mem : Mem w) : Mem w :=
  merge e.XA e.SpX mem (writeRecs (view e.XA e.SpX mem) 0
    (readRecs w 3 e.NT 0 (view e.XA e.SpX mem) ∘
      σTC w e.NT (mks (readRecs w 3 e.NT 0 (view e.XA e.SpX mem)))))
noncomputable def Λ340 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (Λ350 e (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccTC w e.NT).length))
    (cn + KTE e) (mTE e mem)).map (addT (relT e.XA (circTrace (ccTC w e.NT))))
include hc he in
theorem t340 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : ZX e mem)
    (hb : cn + K340 e ≤ e.g.C) :
    (gM P dn Cm Sm ctl0).run O (F340 e) (sA r 340 cn) mem = (Λ340 e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 340 cn (by norm_num)
  have hsel : selE e (sA r 340 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 341 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  unfold K340 at hb
  have ht := t350 (Cm := Cm) (Sm := Sm) O e hc he (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccTC w e.NT).length))
    (cn + KTE e) (mTE e mem) (by omega)
  have ee := compPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := e.cTE) (hC := he.hC) (n := e.NT) (hn := he.hNT) (hw := hw) (hM := rfl)
    (hlen := he.hlT) (hSp := he.hSpT) (pc := 340) (pc1 := 341) (pc2 := 350) (hret := fun _ => rfl)
    (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := he.hC; omega)
    (f2 := F350 e) (mem := mem) (hz := fun a h1 h2 => hz a h1 (by have := he.hSpT; omega))
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hbud := by show cn + 2 * (ccTC w e.NT).cost ≤ e.g.C; unfold KTE at hb; omega)
    (hnf := by
      show none ∉ ((gM P dn Cm Sm ctl0).run O (F350 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccTC w e.NT).length)) 350
          (cn + KTE e)) (mTE e mem)).support
      rw [ht]; exact none_nmem_map_some _)
  rw [show aS r 340 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 340 cn
    from rfl] at ee
  rw [F340, ee]
  show ((gM P dn Cm Sm ctl0).run O (F350 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (ccTC w e.NT).length)) 350
          (cn + KTE e)) (mTE e mem)).map
      (Machine.appendOut (relT e.XA (circTrace (ccTC w e.NT)))) = _
  rw [ht, map_appendOut_some]; rfl
noncomputable def mAs (e : EG w) (mem : Mem w) : Mem w :=
  merge e.g.q.binA e.SpA mem
    (Canon.cnOut (e.XA - e.g.q.binA) e.NT (cpOut e.srcA e.dstA e.NA (view e.g.q.binA e.SpA mem)))
theorem mAs_frame (e : EG w) (he : EGOK e) (mem : Mem w) (a : ℕ)
    (ha : ∀ i < e.NA, e.g.q.binA + e.dstA i ≠ a) (hb : ¬ (e.XA ≤ a ∧ a < e.XA + 3 * e.NT)) :
    mAs e mem a = mem a := by
  have := he.hbX
  unfold mAs merge
  split_ifs with h
  · rw [Canon.cnOut_other _ _ _ _ (by omega),
      cpOut_other _ _ _ _ _ (fun i hi he => ha i hi (by omega))]
    simp only [view]; rw [if_pos (by omega)]; congr 1; omega
  · rfl
theorem cAK_cost (e : EG w) : OblivCircuit.Circuit.cost e.cAK = 2 * e.NA + 3 * e.NT :=
  Canon.cpK_cost _ _ _ _ _ _
theorem cAK_length (e : EG w) : e.cAK.length = e.NA + e.NT := Canon.cpK_length _ _ _ _ _ _
noncomputable def Λ330 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (Λ340 e (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (e.NA + e.NT)))
    (cn + 2 * (2 * e.NA + 3 * e.NT)) (mAs e mem)).map
    (addT (relT e.g.q.binA (circTrace e.cAK)))
include hc he in
theorem t330 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : ZX e mem)
    (hb : cn + K330 e ≤ e.g.C) :
    (gM P dn Cm Sm ctl0).run O (F330 e) (sA r 330 cn) mem = (Λ330 e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 330 cn (by norm_num)
  have hsel : selE e (sA r 330 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r (fun _ => Word.zero w : Regs w 960)) 331 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  unfold K330 at hb
  have hz' : ZX e (mAs e mem) := by
    intro a h1 h2
    rw [mAs_frame e he _ _ (fun i hi => by have := he.hdA i hi; omega) (by omega)]
    exact hz a h1 h2
  have ht := t340 (Cm := Cm) (Sm := Sm) O e hc he
    (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (e.NA + e.NT)))
    (cn + 2 * (2 * e.NA + 3 * e.NT)) _ hz' (by omega)
  have hk : e.cAK.MaxArity 512 := fun g hg =>
    (Canon.cpK_arity _ _ _ _ _ _ g hg).trans (by norm_num)
  have hm : e.cAK.MaxSample (2 ^ w) := Canon.cpK_sample _ _ _ _ _ _
  have h2k : ∀ g ∈ e.cAK, 2 * g.k + 2 < 2 ^ w := fun g hg => by
    have := Canon.cpK_arity _ _ _ _ _ _ g hg
    have : 2 ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  have hadr : ∀ g ∈ e.cAK, ∀ i, g.addr i < e.cA.Sp :=
    Canon.cpK_addr _ _ _ _ _ _ _ he.hsdA (by show _ ≤ e.SpA; have := he.hXS; omega)
  have hrun : ∀ t, OblivCircuit.Circuit.run e.cAK t (view e.cA.base e.cA.Sp mem) =
      Canon.cnOut (e.XA - e.g.q.binA) e.NT (cpOut e.srcA e.dstA e.NA (view e.g.q.binA e.SpA mem)) :=
    fun t => Canon.cpK_run_eq _ _ _ _ _ _ he.hdsA he.hinjA t _
  have ee := circPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := e.cA) (hC := he.hC) (cc := e.cAK) (hM := rfl)
    (hlen := by rw [cAK_length]; exact he.hNAT)
    (hk := hk) (hm := hm) (h2k := h2k) (hadr := hadr) (pc := 330) (pc1 := 331) (pc2 := 340)
    (hret := fun _ => rfl) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by have := he.hC; omega)
    (f2 := F340 e) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hbud := by rw [cAK_cost]; show cn + 2 * (2 * e.NA + 3 * e.NT) ≤ e.g.C; omega)
    (hnf := fun t => by
      rw [hrun t, cAK_cost, cAK_length]
      show none ∉ ((gM P dn Cm Sm ctl0).run O (F340 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (e.NA + e.NT))) 340
          (cn + 2 * (2 * e.NA + 3 * e.NT))) (mAs e mem)).support
      rw [ht]; exact none_nmem_map_some _)
  rw [show aS r 330 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 330 cn
    from rfl] at ee
  rw [cAK_cost, cAK_length] at ee
  rw [F330, ee]
  simp_rw [hrun]
  rw [PMF.bind_const]
  show ((gM P dn Cm Sm ctl0).run O (F340 e)
        (sA (ext r (setIdx (fun _ => Word.zero w : Regs w 960) (e.NA + e.NT))) 340
          (cn + 2 * (2 * e.NA + 3 * e.NT))) (mAs e mem)).map
      (Machine.appendOut (relT e.g.q.binA (circTrace e.cAK))) = _
  rw [ht, map_appendOut_some]; rfl
noncomputable def Λ320 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (nfLaw dRes (runCE O e mem)).bind fun x =>
    (Λ330 e (ext r x.1) (cn + x.2.2.length) (merge e.g.bC e.g.SpC mem x.2.1)).map
      (addT (relT e.g.bC x.2.2))
include hc he in
theorem t320 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : ZX e mem) (hG : G320 O e cn mem) :
    (gM P dn Cm Sm ctl0).run O (F320 e) (sA r 320 cn) mem = (Λ320 O e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 320 cn (by norm_num)
  have hsel : selE e (sA r 320 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r We) 321 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have ht : ∀ x : Res w, some x ∈ (runCE O e mem).support →
      (gM P dn Cm Sm ctl0).run O (F330 e) (sA (ext r x.1) 330 (cn + x.2.2.length))
        (merge e.g.bC e.g.SpC mem x.2.1) =
      (Λ330 e (ext r x.1) (cn + x.2.2.length) (merge e.g.bC e.g.SpC mem x.2.1)).map some :=
    fun x hx => t330 (Cm := Cm) (Sm := Sm) O e hc he _ _ _ (zx_merge e _ _ he.hXA _ _ hz)
      (by have := (hG.2 x hx).2; omega)
  have ee := buildPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := e.cCE) (hC := he.hC) (pc := 320) (pc1 := 321) (pc2 := 330)
    (hret := fun _ => rfl) (W := We) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by
      have := he.hC; have h1 := hG.1
      obtain ⟨o, ho⟩ := (runCE O e mem).support_nonempty
      cases o with
      | none => exact absurd ho h1
      | some x => have := (hG.2 x ho).2; omega)
    (fu := e.fuCe) (f2 := F330 e) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hin := hG.1)
    (hg := fun x hx => ⟨(hG.2 x hx).1, by show cn + x.2.2.length ≤ e.g.C; have := (hG.2 x hx).2; omega,
      by
        show none ∉ ((gM P dn Cm Sm ctl0).run O (F330 e) (sA (ext r x.1) 330 (cn + x.2.2.length))
          (merge e.g.bC e.g.SpC mem x.2.1)).support
        rw [ht x hx]; exact none_nmem_map_some _⟩)
  rw [show aS r 320 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 320 cn
    from rfl] at ee
  rw [F320, ee]
  show ((nfLaw dRes (runCE O e mem)).bind fun x =>
      ((gM P dn Cm Sm ctl0).run O (F330 e) (sA (ext r x.1) 330 (cn + x.2.2.length))
        (merge e.g.bC e.g.SpC mem x.2.1)).map (Machine.appendOut (relT e.g.bC x.2.2))) = _
  rw [CombX.Samp.bcs _ _ (fun x => ((Λ330 e (ext r x.1) (cn + x.2.2.length)
      (merge e.g.bC e.g.SpC mem x.2.1)).map some).map (Machine.appendOut (relT e.g.bC x.2.2)))
    (fun x hx => by rw [ht x (mem_nfLaw dRes _ hG.1 x hx)])]
  rw [bind_map_some]; rfl
noncomputable def Λ310 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (loopLaw (κB e.qBE O mem) (τB e.qBE) e.g.q.B []).bind fun p =>
    (Λ320 O e (baseB r p.1) (cnB cn p.1) (memF e.qBE 0 mem p.1)).map (addT p.2)
theorem memF_frame_hi (q : BLP w) (a : ℕ) :
    ∀ (h : List (Res w)) (k : ℕ) (mem : Mem w), q.bA + q.st * (k + h.length) ≤ a →
      memF q k mem h a = mem a := by
  intro h
  induction h with
  | nil => intro k mem _; rfl
  | cons x h ih =>
    intro k mem ha
    simp only [memF]
    rw [ih (k + 1) _ (by simp only [List.length_cons] at ha; rw [show k + 1 + h.length =
      k + (h.length + 1) by ring]; exact ha)]
    unfold merge
    rw [if_neg]
    intro hc
    have : q.st * (k + 1) ≤ q.st * (k + (h.length + 1)) := Nat.mul_le_mul_left _ (by omega)
    simp only [List.length_cons] at ha
    rw [Nat.mul_succ] at this
    omega
include hc he in
theorem t310 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : ZX e mem) (hG : G310 O e cn mem) :
    (gM P dn Cm Sm ctl0).run O (F310 e) (sA r 310 cn) mem = (Λ310 O e r cn mem).map some := by
  have hw := hc.hw
  obtain ⟨⟨R, hR0, hRin⟩, hfin⟩ := hG
  have hlay : e.g.q.binA + e.g.q.st * e.g.q.B ≤ e.XA := by
    have := ovA_bC e.g; have := he.hXA; simp only [RL.ovA, RL.scr] at *; omega
  have ht : ∀ p ∈ (loopLaw (κB e.qBE O mem) (τB e.qBE) e.g.q.B []).support,
      (gM P dn Cm Sm ctl0).run O (F320 e) (exB e.qBE r cn mem p.1).1 (exB e.qBE r cn mem p.1).2 =
      (Λ320 O e (baseB r p.1) (cnB cn p.1) (memF e.qBE 0 mem p.1)).map some := by
    intro p hp
    have hL : p.1.length = e.g.q.B := by rw [loopLaw_length _ _ _ _ p hp]; simp
    show (gM P dn Cm Sm ctl0).run O (F320 e) (sA (baseB r p.1) 320 (cnB cn p.1))
      (memF e.qBE 0 mem p.1) = _
    exact t320 (Cm := Cm) (Sm := Sm) O e hc he _ _ _
      (fun a h1 h2 => by
        rw [memF_frame_hi e.qBE (e.XA + a) p.1 0 mem
          (by show e.g.q.binA + e.g.q.st * (0 + p.1.length) ≤ e.XA + a; rw [hL, Nat.zero_add]; omega)]
        exact hz a h1 h2)
      (hfin p hp).2
  have ee := binLoop (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O) (q := e.qBE)
    (hw := hw) (hpc := by simp only [EG.qBE]; norm_num) (hP := hc.hP)
    (hD := fun s h => dn_of_pcv s h)
    (hph := fun s hs => by
      simp only [EG.qBE] at hs
      have hs1 : 300 ≤ pcv s := by rcases hs with h | h <;> omega
      have hs2 : pcv s ≤ 370 := by rcases hs with h | h <;> omega
      have hsel : selE e s = none := by rcases hs with h | h <;> simp [selE, h]
      refine ⟨by rw [hc.sel s hs1 hs2, hsel], ?_⟩
      rw [hc.ctl s hs1 hs2 hsel]; rcases hs with h | h <;> simp [ctlE, h])
    (hsel := fun s hs hb => by
      simp only [EG.qBE] at hs; rw [hc.sel s (by omega) (by omega)]
      simp [selE, hs, show (s iR).val < e.g.q.B from hb])
    (hBw := he.hBw) (hCw := he.hC) (r0 := r) (c0 := cn) (m := mem) (R := R) (hRin := hRin)
    (hR0 := hR0) (F := F320 e)
    (hfin := fun p hp => ⟨(hfin p hp).1, by rw [ht p hp]; exact none_nmem_map_some _⟩)
  rw [show aS r e.qBE.p0 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 310 cn
    from rfl] at ee
  rw [F310, ee, CombX.Samp.bcs _ _ (fun p => ((Λ320 O e (baseB r p.1) (cnB cn p.1)
      (memF e.qBE 0 mem p.1)).map some).map (Machine.appendOut p.2)) (fun p hp => by rw [ht p hp])]
  rw [bind_map_some]; rfl
noncomputable def Λ300 (r : Regs w 990) (cn : ℕ) (mem : Mem w) : PMF (R3 w) :=
  (nfLaw dRes (runPE O e mem)).bind fun x =>
    (Λ310 O e (ext r x.1) (cn + x.2.2.length) (merge e.g.q.ovA e.g.SpP mem x.2.1)).map
      (addT (relT e.g.q.ovA x.2.2))
include hc he in
theorem t300 (r : Regs w 990) (cn : ℕ) (mem : Mem w) (hz : ZX e mem) (hG : G300 O e cn mem) :
    (gM P dn Cm Sm ctl0).run O (F300 e) (sA r 300 cn) mem = (Λ300 O e r cn mem).map some := by
  have hw := hc.hw
  have hpc := pcv_sA hw r 300 cn (by norm_num)
  have hsel : selE e (sA r 300 cn) = none := by simp [selE, hpc]
  have hpc1 := aS_pcv hw (ext r We) 301 0 (Word.zero w)
    (Word.zero w) (Word.zero w) (Word.zero w) cn (by norm_num)
  have hlay : e.g.q.ovA + e.g.SpP ≤ e.XA := by
    have := he.hXA; simp only [BG.bC] at this; omega
  have ht : ∀ x : Res w, some x ∈ (runPE O e mem).support →
      (gM P dn Cm Sm ctl0).run O (F310 e) (sA (ext r x.1) 310 (cn + x.2.2.length))
        (merge e.g.q.ovA e.g.SpP mem x.2.1) =
      (Λ310 O e (ext r x.1) (cn + x.2.2.length) (merge e.g.q.ovA e.g.SpP mem x.2.1)).map some :=
    fun x hx => t310 (Cm := Cm) (Sm := Sm) O e hc he _ _ _ (zx_merge e _ _ hlay _ _ hz) (hG.2 x hx).2.2
  have ee := buildPh (P := P) (D := dn) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) (O := O)
    (hP := hc.hP) (cl := e.cPE) (hC := he.hC) (pc := 300) (pc1 := 301) (pc2 := 310)
    (hret := fun _ => rfl) (W := We) (r0 := r) (q := 0) (f := Word.zero w) (k := Word.zero w)
    (b := Word.zero w) (c := Word.zero w) (cn := cn) (hcn := by
      have := he.hC; have h1 := hG.1
      obtain ⟨o, ho⟩ := (runPE O e mem).support_nonempty
      cases o with
      | none => exact absurd ho h1
      | some x => have := (hG.2 x ho).2.1; omega)
    (fu := e.fuPe) (f2 := F310 e) (mem := mem)
    (hPr := by rw [hc.sel _ (by rw [← sA_eq, hpc] <;> omega) (by rw [← sA_eq, hpc] <;> omega)]; exact hsel)
    (hc := by
      rw [← sA_eq, hc.ctl _ (by rw [hpc] <;> omega) (by rw [hpc] <;> omega) hsel]
      simp [ctlE, hpc, entO])
    (hD := dn_of_pcv _ (by rw [hpc1]; norm_num))
    (hPs := by rw [hc.sel _ (by omega) (by omega)]; simp [selE, hpc1])
    (hin := hG.1)
    (hg := fun x hx => ⟨(hG.2 x hx).1, (hG.2 x hx).2.1,
      by
        show none ∉ ((gM P dn Cm Sm ctl0).run O (F310 e) (sA (ext r x.1) 310 (cn + x.2.2.length))
          (merge e.g.q.ovA e.g.SpP mem x.2.1)).support
        rw [ht x hx]; exact none_nmem_map_some _⟩)
  rw [show aS r 300 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) cn = sA r 300 cn
    from rfl] at ee
  rw [F300, ee]
  show ((nfLaw dRes (runPE O e mem)).bind fun x =>
      ((gM P dn Cm Sm ctl0).run O (F310 e) (sA (ext r x.1) 310 (cn + x.2.2.length))
        (merge e.g.q.ovA e.g.SpP mem x.2.1)).map (Machine.appendOut (relT e.g.q.ovA x.2.2))) = _
  rw [CombX.Samp.bcs _ _ (fun x => ((Λ310 O e (ext r x.1) (cn + x.2.2.length)
      (merge e.g.q.ovA e.g.SpP mem x.2.1)).map some).map (Machine.appendOut (relT e.g.q.ovA x.2.2)))
    (fun x hx => by rw [ht x (mem_nfLaw dRes _ hG.1 x hx)])]
  rw [bind_map_some]; rfl
include hc in
theorem tE0 (s0 : Regs w 990) (hs0 : pcv s0 = 0) (hd : dn s0 = false)
    (hcmd : s0 0 = wd w 2) (F : ℕ) (mem0 : Mem w) :
    (gM P dn Cm Sm ctl0).run O (1 + F) s0 mem0 =
      (gM P dn Cm Sm ctl0).run O F (sA s0 300 (cnt s0)) mem0 := by
  have hw := hc.hw
  have h := hc.entry s0 hs0 hd hcmd
  have hst : (gM P dn Cm Sm ctl0).step s0 = .sample 1 Nat.one_pos (fun _ => sA s0 300 (cnt s0)) := by
    rw [gstep _ h.1, h.2]
    have hd' : dn (setT s0 300 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w)) = false :=
      dn_of_pcv _ (by
        have := aS_pcv hw s0 300 0 (Word.zero w) (Word.zero w) (Word.zero w) (Word.zero w) 0
          (by norm_num)
        rw [aS, pcv_setCnt] at this; rw [this]; norm_num)
    simp only [guardOp, fixS, hd', sA, aS]; rfl
  rw [add_comm, run_succ_skip _ _ _ _ _ hst]
include hc he in
theorem extract_eq (s0 : Regs w 990) (hs0 : pcv s0 = 0) (hd : dn s0 = false)
    (hcmd : s0 0 = wd w 2) (mem0 : Mem w) (hz : ZX e mem0) (hG : G300 O e (cnt s0) mem0) :
    (gM P dn Cm Sm ctl0).run O (1 + F300 e) s0 mem0 = (Λ300 O e s0 (cnt s0) mem0).map some := by
  rw [tE0 (Cm := Cm) (Sm := Sm) O e hc s0 hs0 hd hcmd, t300 (Cm := Cm) (Sm := Sm) O e hc he _ _ _ hz hG]
end tails
end CombX.ExtG
end
section
set_option autoImplicit false
namespace CombX.LkB
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.BuildG
variable {w : ℕ}
theorem loopLaw_inv {α : Type} (κ : List α → PMF α) (τ : List α → α → Trace) (Q : List α → Prop)
    (N : ℕ) (hQ : ∀ h x, Q h → h.length < N → x ∈ (κ h).support → Q (h ++ [x])) :
    ∀ k h p, h.length + k ≤ N → Q h → p ∈ (loopLaw κ τ k h).support → Q p.1 := by
  intro k
  induction k with
  | zero => intro h p _ hh hp; simp [loopLaw] at hp; subst hp; exact hh
  | succ k ih =>
    intro h p hN hh hp
    simp only [loopLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hp
    obtain ⟨x, hx, q, hq, rfl⟩ := hp
    exact ih _ q (by simp; omega) (hQ h x hh (by omega) hx) hq
section dec
variable (O : Oracle w) (g : BG w) (hg : BGOK g)
theorem bins_ovA (g : BG w) : g.q.binA + g.q.st * g.q.B ≤ g.q.ovA := by
  simp only [RL.ovA, RL.scr]; omega
end dec
end CombX.LkB
end
section
set_option autoImplicit false
namespace CombX.LoopPi
open OblivRAM CombX.Loop CombX.PiF
variable {α Y : Type}
theorem loopLaw_congr (κ κ' : List α → PMF α) (τ τ' : List α → α → Trace) :
    ∀ (k : ℕ) (h₁ : List α), (∀ h, h₁.length ≤ h.length → h.length < h₁.length + k →
      κ h = κ' h ∧ τ h = τ' h) → loopLaw κ τ k h₁ = loopLaw κ' τ' k h₁ := by
  intro k
  induction k with
  | zero => intro h₁ _; rfl
  | succ k ih =>
    intro h₁ hag
    simp only [loopLaw]
    rw [(hag h₁ le_rfl (by omega)).1, (hag h₁ le_rfl (by omega)).2]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rw [ih (h₁ ++ [x]) (fun h hh hh' => hag h (by simp at hh; omega) (by simp at hh'; omega))]
end CombX.LoopPi
end
section
set_option autoImplicit false
namespace CombX.BinLat
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF PerfORAM
open OblivCircuit (Rec readRecs)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem withBins_out (q : RDP) (m : Mem w) (y : ℕ → Fin q.μ → Rec w 3) (a : ℕ)
    (ha : a < q.binA ∨ q.binA + q.st * q.B ≤ a) : withBins q m y a = m a := by
  unfold withBins
  refine setRegs_out q m _ q.B a fun j hj => ?_
  have : q.st * (j + 1) ≤ q.st * q.B := Nat.mul_le_mul_left _ hj
  rw [Nat.mul_add, Nat.mul_one] at this
  simp only [bb]
  rcases ha with ha | ha
  · left; have := Nat.zero_le (q.st * j); omega
  · right; omega
end CombX.BinLat
end
section
set_option autoImplicit false
namespace CombX.PileLat
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat PerfORAM CombX.Wrap SmallX.EmbedR960
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem pIn_distinct (g : BG w) (β : ℕ → ℕ) (J : Fin g.q.n → Elem w) (t : List ℕ)
    (π : Equiv.Perm (Fin g.q.n)) (hJ : DistinctKeys J) : DistinctKeys (pIn g β J t π) := by
  have hJπ : DistinctKeys (J ∘ ⇑π) := fun i j k v v' hi hj =>
    π.injective (hJ (π i) (π j) k v v' hi hj)
  exact pileI_distinct _ _ _ (ovE_distinct _ _ _ _ hJπ)
theorem cuckoo_build_law {K n fuel j m s : ℕ} {M : Machine w K}
    {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {St : (Fin n → Option (OblivHTSpec.Bins j)) → Finset (Fin n)} {tb te : Trace}
    {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.CuckooSpec M Hk fuel j m s Rep St tb te LT)
    (O : Oracle w) (I : Fin n → Elem w) (hI : DistinctKeys I) (hG : OblivHTSpec.GoodC j s (Hk O) I)
    (d : Regs w K × Mem w × Trace) :
    ∃ μ : PMF (Regs w K × Mem w),
      nfLaw d (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr I)) =
        μ.map (fun x => (x.1, x.2, tb)) ∧
      ∀ x ∈ μ.support, Rep O (OblivHTSpec.dropS (St (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I)) I)
          x.1 x.2 ∧
        ∃ A : Fin m → Option (Fin n), (∀ p q i, A p = some i → A q = some i → p = q) ∧
          (∀ i, i ∈ St (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) ↔ ∃ p, A p = some i) ∧
          readArrAt (3 * n) m x.2 = placeArr I A := by
  obtain ⟨μ, h1, h2⟩ := S.build O I 1 hI hG
  refine ⟨μ, ?_, h2⟩
  have e : I ∘ ⇑(1 : Equiv.Perm (Fin n)) = I := rfl
  rw [e] at h1
  rw [h1]
  unfold nfLaw
  rw [PMF.map_comp]
  rfl
end CombX.PileLat
end
section
namespace OblivRAMLib.CuckooHT
open OblivRAM OblivHT OblivRAMLib.TwoChoice OptBins
open OblivCircuit (uprob)
variable {w n : ℕ}
def keyOf : Elem w → Word w
  | some (k, _) => k
  | none => Word.zero w
theorem goodC_bound (hw : 1 ≤ w) {j s : ℕ} (hj : j ≤ w) (hn : 0 < n) (hm : 16 * n ≤ 2 ^ j)
    (I : Fin n → Elem w) (hI : DistinctKeys I) :
    ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s O I}).toReal ≤
      4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  classical
  have hu := uniform_prob_eq (α := Oracle w) (fun O => ¬ GoodC j s O I)
  rw [hu]
  set R := Finset.univ.filter fun i => I i ≠ none with hR
  set n' := R.card
  let e : Fin n' ≃ R := R.equivFin.symm
  let kt : Fin n' → Word w := fun t => keyOf (I (e t))
  have hreal : ∀ t, ∃ v, I (e t) = some (kt t, v) := by
    intro t
    have := (Finset.mem_filter.mp (e t).2).2
    rcases h : I (e t) with _ | ⟨k, v⟩
    · exact absurd h this
    · exact ⟨v, by simp [kt, h, keyOf]⟩
  have hz : Word.zero w ≠ Word.ofNat w 1 := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hkt : Function.Injective kt := by
    intro t t' h
    obtain ⟨v, hv⟩ := hreal t
    obtain ⟨v', hv'⟩ := hreal t'
    rw [h] at hv
    exact e.injective (Subtype.ext (hI _ _ _ _ _ hv hv'))
  have hinj : Function.Injective (Sum.elim (fun t => hp0 (kt t)) (fun t => hp1 (kt t))) := by
    rintro (x | x) (y | y) hxy
    · have := congrFun hxy 0; simp [hp0] at this; rw [hkt this]
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this hz
    · have := congrFun hxy 1; simp [hp0, hp1] at this; exact absurd this.symm hz
    · have := congrFun hxy 0; simp [hp1] at this; rw [hkt this]
  have hnn : n' ≤ n := by
    calc n' ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := by simp
  have hb := oracle_cuckoo_fail_le (s := s) (k := n - n') hj (by omega)
    (by rw [Nat.add_sub_cancel' hnn]; exact hm) _ _ hinj
  rw [Nat.add_sub_cancel' hnn] at hb
  refine le_trans (uprob_mono ?_) hb
  intro O hG hV
  apply hG
  obtain ⟨a, h1, h2, h3⟩ := hV
  refine ⟨fun i => if h : I i ≠ none then a (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩) else none, ?_, ?_, ?_⟩
  · intro i k v hi
    have hne : I i ≠ none := by rw [hi]; simp
    simp only [dif_pos hne]
    set t := e.symm ⟨i, _⟩
    have het : (e t : Fin n) = i := by simp [t]
    have hk : kt t = k := by simp only [kt, het, hi, keyOf]
    rcases h1 t with h | h | h
    · exact Or.inl h
    · right; left; rw [h]; simp [hsh, hk]
    · right; right; rw [h]; simp [hsh, hk]
  · intro i i' hne heq
    have hi : I i ≠ none := by intro h; apply hne; simp [h]
    have hi' : I i' ≠ none := by intro h; rw [heq] at hne; apply hne; simp [h]
    simp only [dif_pos hi, dif_pos hi'] at hne heq
    have := h2 _ _ hne heq
    have := congrArg (fun t => (e t : Fin n)) this
    simpa using this
  · refine le_trans ?_ h3
    rcases Nat.eq_zero_or_pos n' with h0 | hpos
    · have hRe : R = ∅ := Finset.card_eq_zero.mp h0
      have : (Finset.univ.filter fun i => I i ≠ none ∧
          (if h : I i ≠ none then a (e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩)
            else none) = none) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro hne
        have : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hRe] at this; simp at this
      rw [this]; simp
    refine Finset.card_le_card_of_injOn
      (fun i => if h : I i ≠ none then e.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩ else ⟨0, hpos⟩) ?_ ?_
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      obtain ⟨hne, hnone⟩ := hi
      simp only [dif_pos hne] at hnone
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, dif_pos hne]
      exact hnone
    · intro i hi i' hi' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hi'
      simp only [dif_pos hi.1, dif_pos hi'.1] at heq
      have := congrArg (fun t => (e t : Fin n)) heq
      simpa using this
end OblivRAMLib.CuckooHT
end
section
set_option autoImplicit false
namespace OblivRAMLib2.Retag
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib.CuckooHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
theorem tag_inj (τ b : ℕ) (hw : 1 ≤ w) (hb : b + 2 ≤ 2 ^ w) :
    Function.Injective (Sum.elim (fun k => tagF τ b (hp0 k)) (fun k => tagF τ b (hp1 k)) :
      Word w ⊕ Word w → (Fin 3 → Word w)) := by
  have hz : Word.ofNat w 1 ≠ Word.zero w := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
    exact absurd this (by norm_num)
  have hne : Word.ofNat w (b + 0) ≠ Word.ofNat w (b + 1) := by
    intro h
    have := congrArg Fin.val h
    simp only [Word.ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  rintro (x | x) (y | y) hxy
  · have := congrFun hxy 0; simp [tagF, hp0] at this; rw [this]
  · have := congrFun hxy 1; simp [tagF, hp0, hp1, hz] at this; exact absurd this hne
  · have := congrFun hxy 1; simp [tagF, hp0, hp1, hz] at this; exact absurd this.symm hne
  · have := congrFun hxy 0; simp [tagF, hp1] at this; rw [this]
def hshT (j τ b : ℕ) (O : Oracle w) (k : Word w) : Fin (2 ^ j) × Fin (2 ^ j) :=
  hsh j (O ∘ tagF τ b) k
theorem hshT_uniform {j : ℕ} (τ b : ℕ) (hw : 1 ≤ w) (hj : j ≤ w) (hb : b + 2 ≤ 2 ^ w) :
    (PMF.uniformOfFintype (Oracle w)).map (hshT j τ b) =
      PMF.uniformOfFintype (Word w → Fin (2 ^ j) × Fin (2 ^ j)) := by
  classical
  apply close_zero_eq
  intro E
  rw [PMF.toOuterMeasure_map_apply]
  have h1 := uniform_prob_eq (α := Oracle w) (fun O => hshT j τ b O ∈ E)
  have h2 := uniform_prob_eq (α := Word w → Fin (2 ^ j) × Fin (2 ^ j)) (fun F => F ∈ E)
  simp only [Set.ofPred_mem_eq] at h2
  have h1' : ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure (hshT j τ b ⁻¹' E)).toReal =
      uprob (fun O => hshT j τ b O ∈ E) := h1
  rw [h1', h2]
  have k1 := uprob_restrict (X := Word w) _ (tag_inj τ b hw hb)
    (fun y => (fun k => (red w j (y (Sum.inl k)), red w j (y (Sum.inr k)))) ∈ E)
  have k2 := uprob_red (ι := Word w ⊕ Word w) hj
    (fun z => (fun k => (z (Sum.inl k), z (Sum.inr k))) ∈ E)
  let e : (Word w ⊕ Word w → Fin (2 ^ j)) ≃ (Word w → Fin (2 ^ j) × Fin (2 ^ j)) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm
  have k3 := uprob_equiv e (fun F => F ∈ E)
  have : uprob (fun O => hshT j τ b O ∈ E) =
      uprob (fun F : Word w → Fin (2 ^ j) × Fin (2 ^ j) => F ∈ E) := by
    rw [← k3]
    exact k1.trans k2
  rw [this]; simp
def GoodH {j : ℕ} (s : ℕ) (F : Word w → Fin (2 ^ j) × Fin (2 ^ j)) (I : Fin n → Elem w) : Prop :=
  ∃ asg : Fin n → Option (Fin (2 ^ j)),
    (∀ i k v, I i = some (k, v) → asg i = none ∨ asg i = some (F k).1 ∨ asg i = some (F k).2) ∧
    (∀ i i', asg i ≠ none → asg i = asg i' → i = i') ∧
    (Finset.univ.filter fun i => I i ≠ none ∧ asg i = none).card ≤ s
theorem goodC_tag_prob (hw : 1 ≤ w) {j s : ℕ} (hj : j ≤ w) (τ b : ℕ) (hb : b + 2 ≤ 2 ^ w)
    (I : Fin n → Elem w) :
    ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s (O ∘ tagF τ b) I}).toReal =
      ((PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | ¬ GoodC j s O I}).toReal := by
  have e1 : {O : Oracle w | ¬ GoodC j s (O ∘ tagF τ b) I} =
      hshT j τ b ⁻¹' {F | ¬ GoodH s F I} := rfl
  have e2 : {O : Oracle w | ¬ GoodC j s O I} = hsh j ⁻¹' {F | ¬ GoodH s F I} := rfl
  rw [e1, e2, ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply,
    hshT_uniform τ b hw hj hb, hsh_uniform hw hj]
open OblivRAMLib2.SecX
end OblivRAMLib2.Retag
end
section
set_option autoImplicit false
namespace CombX.Fact0
open OblivRAMLib
variable {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X] {n : ℕ}
omit [Fintype D] [Fintype X] [Nonempty X] in
theorem updM_other (q : Fin n → D) (O : D → X) (v : Fin n → X) (d : D) (hd : ∀ p, q p ≠ d) :
    updM q O v d = O d := by
  simp only [updM]; rw [dif_neg (by rintro ⟨p, hp⟩; exact hd p hp)]
end CombX.Fact0
end
section
set_option autoImplicit false
namespace CombX.BadG
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.Retag
open OblivCircuit (uprob)
variable {w : ℕ}
def splitE {D X : Type} (S : Set D) [DecidablePred (· ∈ S)] :
    (D → X) ≃ ({d // d ∈ S} → X) × ({d // d ∉ S} → X) where
  toFun O := (fun a => O a.1, fun b => O b.1)
  invFun p d := if h : d ∈ S then p.1 ⟨d, h⟩ else p.2 ⟨d, h⟩
  left_inv O := by funext d; by_cases h : d ∈ S <;> simp [h]
  right_inv p := by
    refine Prod.ext (funext fun a => ?_) (funext fun b => ?_)
    · simp [a.2]
    · simp [b.2]
theorem uprob_prod_le {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (F : α → β → Prop) (ε : ℝ) (h : ∀ b, uprob (fun a => F a b) ≤ ε) :
    uprob (fun x : α × β => F x.1 x.2) ≤ ε := by
  classical
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hb : ∀ b, ((Finset.univ.filter fun a => F a b).card : ℝ) ≤ ε * Fintype.card α := by
    intro b
    have := h b
    rw [OptBinsSol.uprob_eq] at this
    rwa [div_le_iff₀ hα] at this
  rw [OptBinsSol.uprob_eq]
  have hc : (Finset.univ.filter fun x : α × β => F x.1 x.2).card =
      ∑ b : β, (Finset.univ.filter fun a => F a b).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.card_filter]
  rw [hc, Fintype.card_prod, div_le_iff₀ (by push_cast; positivity)]
  push_cast
  calc (∑ b : β, ((Finset.univ.filter fun a => F a b).card : ℝ))
      ≤ ∑ _b : β, ε * Fintype.card α := Finset.sum_le_sum fun b _ => hb b
    _ = ε * (Fintype.card α * Fintype.card β) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
theorem bad_split {D X : Type} [Fintype D] [DecidableEq D] [Fintype X] [Nonempty X] (S : Set D)
    [DecidablePred (· ∈ S)] (Bad : (D → X) → Prop) (ε : ℝ)
    (h : ∀ O : D → X, uprob (fun O' : D → X => Bad (fun d => if d ∈ S then O' d else O d)) ≤ ε) :
    uprob Bad ≤ ε := by
  classical
  set e := splitE (X := X) S
  have hne1 : Nonempty ({d // d ∈ S} → X) := inferInstance
  have hne2 : Nonempty ({d // d ∉ S} → X) := inferInstance
  have e1 : uprob Bad = uprob (fun p : ({d // d ∈ S} → X) × ({d // d ∉ S} → X) => Bad (e.symm p)) := by
    rw [← uprob_equiv e.symm Bad]
  rw [e1]
  refine uprob_prod_le (fun a b => Bad (e.symm (a, b))) ε fun b => ?_
  set O0 : D → X := e.symm (Classical.arbitrary _, b)
  have hO0 : ∀ O' : D → X, (fun d => if d ∈ S then O' d else O0 d) = e.symm ((e O').1, b) := by
    intro O'
    funext d
    by_cases hd : d ∈ S
    · simp [e, splitE, O0, hd]
    · simp [e, splitE, O0, hd]
  have := h O0
  simp only [hO0] at this
  have h2 := uprob_equiv e (fun p => Bad (e.symm (p.1, b)))
  have h3 := uprob_fst (β := {d // d ∉ S} → X) (fun a => Bad (e.symm (a, b)))
  rw [← h3, ← h2]
  exact this
theorem tagF_mem (τ b : ℕ) (x : Fin 3 → Word w) : tagF τ b x ∈ tagS (w := w) τ b := by
  refine ⟨rfl, ?_⟩
  show Word.ofNat w (b + if x 1 = Word.zero w then 0 else 1) = Word.ofNat w b ∨
    Word.ofNat w (b + if x 1 = Word.zero w then 0 else 1) = Word.ofNat w (b + 1)
  split_ifs
  · left; rfl
  · right; rfl
theorem goodC_zero {j s : ℕ} (O : Oracle w) (I : Fin 0 → Elem w) : CuckooHT.GoodC j s O I :=
  ⟨fun _ => none, fun i => i.elim0, fun i => i.elim0, by simp⟩
theorem goodC_tag_bad (hw : 1 ≤ w) {n j s : ℕ} (hj : j ≤ w) (τ b : ℕ) (hb : b + 2 ≤ 2 ^ w)
    (hm : 16 * n ≤ 2 ^ j) (I : Oracle w → Fin n → Elem w)
    (hI : ∀ O O' : Oracle w, (∀ x, x ∉ tagS τ b → O x = O' x) → I O = I O')
    (hD : ∀ O, DistinctKeys (I O)) :
    uprob (fun O : Oracle w => ¬ CuckooHT.GoodC j s (O ∘ tagF τ b) (I O)) ≤
      4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [OptBinsSol.uprob_eq_zero fun O h => h (goodC_zero _ _)]
    simp
  refine bad_split (tagS τ b) _ _ fun O => ?_
  have e : ∀ O' : Oracle w, ((fun d => if d ∈ tagS τ b then O' d else O d) ∘ tagF τ b) =
      O' ∘ tagF τ b := fun O' => funext fun x => by
    simp only [Function.comp_apply, if_pos (tagF_mem τ b x)]
  have e2 : ∀ O' : Oracle w, I (fun d => if d ∈ tagS τ b then O' d else O d) = I O :=
    fun O' => hI _ _ fun x hx => by simp only [if_neg hx]
  simp only [e, e2]
  rw [← uniform_prob_eq, goodC_tag_prob hw hj τ b hb]
  exact CuckooHT.goodC_bound hw hj hn hm (I O) (hD O)
theorem upd_tag {N : ℕ} (τ b : ℕ) (q : Fin N → (Fin 3 → Word w)) (hq : ∀ p, q p ∉ tagS τ b)
    (O : Oracle w) (v : Fin N → Word w) :
    CombX.Fact0.updM q O v ∘ tagF τ b = O ∘ tagF τ b :=
  funext fun x => CombX.Fact0.updM_other q O v _ fun p hp => hq p (hp ▸ tagF_mem τ b x)
theorem goodC_tag_bad_upd (hw : 1 ≤ w) {n j s N : ℕ} (hj : j ≤ w) (τ b : ℕ) (hb : b + 2 ≤ 2 ^ w)
    (hm : 16 * n ≤ 2 ^ j) (q : Fin N → (Fin 3 → Word w)) (hq : ∀ p, q p ∉ tagS τ b)
    (v : Fin N → Word w) (I : Fin n → Elem w) (hD : DistinctKeys I) :
    uprob (fun O : Oracle w => ¬ CuckooHT.GoodC j s (CombX.Fact0.updM q O v ∘ tagF τ b) I) ≤
      4 * ((s + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (s + 1) := by
  simp only [upd_tag τ b q hq]
  exact goodC_tag_bad hw hj τ b hb hm (fun _ => I) (fun _ _ _ => rfl) (fun _ => hD)
open CombX.BuildG CombX.PileLat CombX.SubIn CombX.FictBins CombX.Roles
theorem pile_bad (hw : 1 ≤ w) (g : BG w) (β : ℕ → ℕ) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (t : List ℕ) (π : Equiv.Perm (Fin g.q.n)) {j s N : ℕ} (hj : j ≤ w) (τ b : ℕ)
    (hb : b + 2 ≤ 2 ^ w) (hm : 16 * (g.q.n - g.q.nK) ≤ 2 ^ j)
    (q : Fin N → (Fin 3 → Word w)) (hq : ∀ p, q p ∉ tagS τ b) (v : Fin N → Word w) :
    uprob (fun O : Oracle w =>
        ¬ CuckooHT.GoodC j s (CombX.Fact0.updM q O v ∘ tagF τ b) (pIn g β J t π)) ≤
      4 * ((s + 1).factorial : ℝ) / (32 * ((g.q.n - g.q.nK : ℕ) : ℝ)) ^ (s + 1) :=
  goodC_tag_bad_upd hw hj τ b hb hm q hq v _ (pIn_distinct g β J t π hJ)
theorem Xb_distinct (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (j : Fin g.q.B) : DistinctKeys (Xb g J Ro j) := by
  intro s s' k v v' hs hs'
  unfold Xb at hs hs'
  rcases h1 : rinv Ro (Sum.inl (j, s)) with _ | i
  · rw [h1] at hs; simp at hs
  rcases h2 : rinv Ro (Sum.inl (j, s')) with _ | i'
  · rw [h2] at hs'; simp at hs'
  rw [h1] at hs; rw [h2] at hs'
  simp only [Option.bind_some] at hs hs'
  have hii := hJ i i' k v v' hs hs'
  subst hii
  have r1 : Ro i = Sum.inl (j, s) := by
    unfold rinv at h1
    split_ifs at h1 with hex
    · simp only [Option.some.injEq] at h1; rw [← h1]; exact Classical.choose_spec hex
  have r2 : Ro i = Sum.inl (j, s') := by
    unfold rinv at h2
    split_ifs at h2 with hex
    · simp only [Option.some.injEq] at h2; rw [← h2]; exact Classical.choose_spec hex
  rw [r1] at r2
  simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at r2
  exact r2
theorem bins_bad (hw : 1 ≤ w) (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {j s N : ℕ} (hj : j ≤ w) (τ b : ℕ)
    (hb : b + 2 ≤ 2 ^ w) (hm : 16 * g.q.μ ≤ 2 ^ j)
    (q : Fin N → (Fin 3 → Word w)) (hq : ∀ p, q p ∉ tagS τ b) (v : Fin N → Word w) :
    uprob (fun O : Oracle w => ∃ i : Fin g.q.B,
        ¬ CuckooHT.GoodC j s (CombX.Fact0.updM q O v ∘ tagF τ b) (Xb g J Ro i)) ≤
      g.q.B * (4 * ((s + 1).factorial : ℝ) / (32 * (g.q.μ : ℝ)) ^ (s + 1)) := by
  refine le_trans (OptBinsSol.uprob_exists_le _) ?_
  calc (∑ i : Fin g.q.B, uprob (fun O : Oracle w =>
          ¬ CuckooHT.GoodC j s (CombX.Fact0.updM q O v ∘ tagF τ b) (Xb g J Ro i)))
      ≤ ∑ _i : Fin g.q.B, 4 * ((s + 1).factorial : ℝ) / (32 * (g.q.μ : ℝ)) ^ (s + 1) :=
        Finset.sum_le_sum fun i _ =>
          goodC_tag_bad_upd hw hj τ b hb hm q hq v _ (Xb_distinct g J hJ Ro i)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
end CombX.BadG
end
section
set_option autoImplicit false
namespace CombX.CombSIn
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildPh CombX.BuildG CombX.StashPh CombX.SubIn CombX.FictBins CombX.Roles
variable {w : ℕ}
theorem memF_at (q : BLP w) (m : Mem w) :
    ∀ (h : List (Res w)) (j : ℕ) (hj : j < h.length) (a : ℕ), a < q.st →
      memF q 0 m h (q.bA + q.st * j + a) = (h[j]'hj).2.1 a := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro j hj; simp at hj
  | append_singleton h x ih =>
    intro j hj a ha
    rw [memF_snoc, Nat.zero_add]
    have hj' : j < h.length + 1 := by simpa using hj
    unfold merge
    rcases Nat.lt_or_ge j h.length with hjl | hjl
    · have hle : q.st * j + q.st ≤ q.st * h.length := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hjl
      rw [if_neg (by omega), ih j hjl a ha, List.getElem_append_left hjl]
    · have hje : j = h.length := by omega
      subst hje
      have ex : (h ++ [x])[h.length]'hj = x := by simp
      rw [if_pos ⟨by omega, by omega⟩, ex, Nat.add_sub_cancel_left]
theorem cpOut_at (src dst : ℕ → ℕ) (N : ℕ) (V : ℕ → Word w)
    (hinj : ∀ i < N, ∀ j < N, dst i = dst j → i = j) (a : ℕ) (ha : a < N) :
    cpOut src dst N V (dst a) = V (src a) := by
  classical
  unfold cpOut
  have hex : ∃ i, i < N ∧ dst i = dst a := ⟨a, ha, rfl⟩
  rw [dif_pos hex]
  have hs := Nat.find_spec hex
  rw [hinj _ hs.1 a ha hs.2]
theorem srcC_lt (μ mb st cOff B : ℕ) (hst : 3 * μ + 3 * mb ≤ st) (i : ℕ) (hi : i < 3 * (B * mb)) :
    srcC μ mb st cOff B i < st * B := by
  have hmb : 0 < mb := Nat.pos_of_ne_zero fun h => by rw [h] at hi; simp at hi
  unfold srcC
  rw [if_pos hi]
  have h1 : i / (3 * mb) < B := Nat.div_lt_of_lt_mul (by
    calc i < 3 * (B * mb) := hi
      _ = 3 * mb * B := by ring)
  have h2 := Nat.mod_lt i (show 0 < 3 * mb by omega)
  have h3 : st * (i / (3 * mb)) + st ≤ st * B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
  omega
theorem dstC_inj (cOff N : ℕ) : ∀ i < N, ∀ j < N, dstC cOff i = dstC cOff j → i = j := by
  intro i _ j _ h; unfold dstC at h; omega
theorem srcdst_lt (μ mb st cOff B SpI : ℕ) (hst : 3 * μ + 3 * mb ≤ st) (hcO : st * B ≤ cOff)
    (hSpI : cOff + 3 * (B * mb) ≤ SpI) :
    ∀ i < 3 * (B * mb), srcC μ mb st cOff B i < SpI ∧ dstC cOff i < SpI := by
  intro i hi
  have := srcC_lt μ mb st cOff B hst i hi
  unfold dstC; omega
theorem combS_view (binA cOff SpI SpC μ mb st B : ℕ) (mem : Mem w) (S : Fin B → Fin mb → Elem w)
    (hst : 3 * μ + 3 * mb ≤ st) (hcO : st * B ≤ cOff) (hSpI : cOff + 3 * (B * mb) ≤ SpI)
    (hSpC : 3 * (B * mb) ≤ SpC)
    (hS : ∀ (j : Fin B) (i : Fin mb) (c : Fin 3),
      mem (binA + st * j.val + 3 * μ + 3 * i.val + c.val) = encElem (S j i) c)
    (hz : ∀ a, 3 * (B * mb) ≤ a → a < SpC → mem (binA + cOff + a) = Word.zero w) :
    view (binA + cOff) SpC (mCp (srcC μ mb st cOff B) (dstC cOff) (3 * (B * mb)) binA SpI mem) =
      loadArr (combI S) := by
  funext a
  unfold view loadArr
  by_cases ha : a < 3 * (B * mb)
  · have hmb : 0 < mb := Nat.pos_of_ne_zero fun h => by rw [h] at ha; simp at ha
    rw [if_pos (by omega), dif_pos ha]
    unfold mCp merge
    rw [if_pos (by omega)]
    have e1 : binA + cOff + a - binA = dstC cOff a := by unfold dstC; omega
    rw [e1, cpOut_at _ _ _ _ (dstC_inj cOff _) a ha]
    unfold view
    rw [if_pos (srcdst_lt μ mb st cOff B SpI hst hcO hSpI a ha).1]
    unfold srcC
    rw [if_pos ha]
    set j := a / (3 * mb) with hjd
    set r := a % (3 * mb) with hrd
    have hj : j < B := Nat.div_lt_of_lt_mul (by
      calc a < 3 * (B * mb) := ha
        _ = 3 * mb * B := by ring)
    have hr : r < 3 * mb := Nat.mod_lt _ (by omega)
    have h0 := Nat.div_add_mod a (3 * mb)
    have ha' : a = 3 * (mb * j) + r := by rw [← h0]; ring
    have hi : r / 3 < mb := by omega
    have hS' := hS ⟨j, hj⟩ ⟨r / 3, hi⟩ ⟨r % 3, Nat.mod_lt _ (by norm_num)⟩
    simp only at hS'
    have e2 : binA + (st * j + 3 * μ + r) = binA + st * j + 3 * μ + 3 * (r / 3) + r % 3 := by omega
    rw [e2, hS']
    have e3 : a / 3 = mb * j + r / 3 := by omega
    have e4 : a % 3 = r % 3 := by omega
    unfold combI
    congr 1
    · congr 1
      · apply Fin.ext; simp only
        rw [e3, Nat.add_comm, Nat.add_mul_div_left _ _ hmb, Nat.div_eq_of_lt hi, Nat.zero_add]
      · apply Fin.ext; simp only
        rw [e3, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    · apply Fin.ext; simp only; exact e4.symm
  · rw [dif_neg ha]
    split_ifs with h1
    · rw [mCp_frame _ _ _ _ _ _ _ (fun i hi he => by unfold dstC at he; omega)]
      exact hz a (by omega) h1
    · rfl
theorem bins_hS (q : BLP w) (m : Mem w) (μ mb : ℕ) (hst : 3 * μ + 3 * mb ≤ q.st)
    (h : List (Res w)) (hB : h.length = q.B) (S : Fin q.B → Fin mb → Elem w)
    (hx : ∀ (j : Fin q.B) (i : Fin mb) (c : Fin 3),
      (h[j.val]'(by rw [hB]; exact j.2)).2.1 (3 * μ + 3 * i.val + c.val) = encElem (S j i) c) :
    ∀ (j : Fin q.B) (i : Fin mb) (c : Fin 3),
      memF q 0 m h (q.bA + q.st * j.val + 3 * μ + 3 * i.val + c.val) = encElem (S j i) c := by
  intro j i c
  have e : q.bA + q.st * j.val + 3 * μ + 3 * i.val + c.val =
      q.bA + q.st * j.val + (3 * μ + 3 * i.val + c.val) := by ring
  rw [e, memF_at q m h j.val (by rw [hB]; exact j.2) _ (by have := i.2; have := c.2; omega)]
  exact hx j i c
theorem Xb_key_inj (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (j j' : Fin g.q.B) (s s' : Fin g.q.μ)
    (k v v' : Word w) (hs : Xb g J Ro j s = some (k, v)) (hs' : Xb g J Ro j' s' = some (k, v')) :
    j = j' ∧ s = s' := by
  unfold Xb at hs hs'
  rcases h1 : rinv Ro (Sum.inl (j, s)) with _ | i
  · rw [h1] at hs; simp at hs
  rcases h2 : rinv Ro (Sum.inl (j', s')) with _ | i'
  · rw [h2] at hs'; simp at hs'
  rw [h1] at hs; rw [h2] at hs'
  simp only [Option.bind_some] at hs hs'
  have hii := hJ i i' k v v' hs hs'
  subst hii
  have r1 : Ro i = Sum.inl (j, s) := by
    unfold rinv at h1
    split_ifs at h1 with hex
    · simp only [Option.some.injEq] at h1; rw [← h1]; exact Classical.choose_spec hex
  have r2 : Ro i = Sum.inl (j', s') := by
    unfold rinv at h2
    split_ifs at h2 with hex
    · simp only [Option.some.injEq] at h2; rw [← h2]; exact Classical.choose_spec hex
  rw [r1] at r2
  simp only [Sum.inl.injEq, Prod.mk.injEq] at r2
  exact r2
theorem combI_distinct (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {mb : ℕ} (A : Fin g.q.B → Fin mb → Option (Fin g.q.μ))
    (hA : ∀ j p p' i, A j p = some i → A j p' = some i → p = p') :
    DistinctKeys (combI (fun j => placeArr (Xb g J Ro j) (A j))) := by
  intro p p' k v v' hp hp'
  unfold combI at hp hp'
  simp only [placeArr] at hp hp'
  rcases hi : A ⟨p.val / mb, div_lt_of_fin p⟩ ⟨p.val % mb, Nat.mod_lt _ (pos_of_fin p)⟩ with _ | i
  · rw [hi] at hp; simp at hp
  rcases hi' : A ⟨p'.val / mb, div_lt_of_fin p'⟩ ⟨p'.val % mb, Nat.mod_lt _ (pos_of_fin p')⟩ with _ | i'
  · rw [hi'] at hp'; simp at hp'
  rw [hi] at hp; rw [hi'] at hp'
  simp only at hp hp'
  obtain ⟨hjj, hss⟩ := Xb_key_inj g J hJ Ro _ _ i i' k v v' hp hp'
  simp only [Fin.mk.injEq] at hjj
  subst hss
  have hq : (⟨p.val % mb, Nat.mod_lt _ (pos_of_fin p)⟩ : Fin mb) =
      ⟨p'.val % mb, Nat.mod_lt _ (pos_of_fin p')⟩ := by
    apply hA ⟨p.val / mb, div_lt_of_fin p⟩ _ _ i hi
    have e : (⟨p.val / mb, div_lt_of_fin p⟩ : Fin g.q.B) = ⟨p'.val / mb, div_lt_of_fin p'⟩ :=
      Fin.ext hjj
    rw [e]; exact hi'
  simp only [Fin.mk.injEq] at hq
  apply Fin.ext
  rw [← Nat.div_add_mod p.val mb, ← Nat.div_add_mod p'.val mb, hjj, hq]
open CombX.BadG OblivRAMLib2.Retag
open OblivCircuit (uprob)
theorem combS_bad (hw : 1 ≤ w) (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {Λ : Type} {jB mb jC sC N : ℕ}
    (stp : (Fin g.q.μ → Option (SmallX.Bins jB)) → Λ → Fin mb → Option (Fin g.q.μ))
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (l : Fin g.q.B → Λ) (σ : Fin g.q.B → Equiv.Perm (Fin mb))
    (hjC : jC ≤ w) (τB bB τC bC : ℕ) (hbC : bC + 2 ≤ 2 ^ w)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hm : 16 * (g.q.B * mb) ≤ 2 ^ jC)
    (q : Fin N → (Fin 3 → Word w)) (hqB : ∀ p, q p ∉ tagS τB bB) (hqC : ∀ p, q p ∉ tagS τC bC)
    (v : Fin N → Word w) :
    uprob (fun O : Oracle w => ¬ CuckooHT.GoodC jC sC (CombX.Fact0.updM q O v ∘ tagF τC bC)
        (combI (fun j => placeArr (Xb g J Ro j)
          (stp (SmallX.hvec (OblivRAMLib.TwoChoice.hsh jB (CombX.Fact0.updM q O v ∘ tagF τB bB))
            (Xb g J Ro j)) (l j) ∘ ⇑(σ j))))) ≤
      4 * ((sC + 1).factorial : ℝ) / (32 * ((g.q.B * mb : ℕ) : ℝ)) ^ (sC + 1) := by
  simp only [upd_tag τC bC q hqC, upd_tag τB bB q hqB]
  refine goodC_tag_bad hw hjC τC bC hbC hm _ (fun O O' hOO => ?_) (fun O => ?_)
  · have e : O ∘ tagF τB bB = O' ∘ tagF τB bB :=
      funext fun x => hOO _ (hdisj _ (tagF_mem τB bB x))
    rw [e]
  · exact combI_distinct g J hJ Ro _ fun j p p' i h1 h2 => (σ j).injective (hstp _ _ _ _ i h1 h2)
end CombX.CombSIn
end
section
set_option autoImplicit false
namespace CombX.Real140
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.Ctl CombX.LkB CombX.Look OblivRAMLib OblivRAMLib.Machine PerfORAM CombX.Wrap SmallX.EmbedR960
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
theorem Zm_ag (g : BG w) (m : Mem w) : ∀ a, 3 * g.q.n ≤ a → Zm g m a = m a := by
  intro a ha
  unfold Zm CombX.Junk.ovJ
  rw [if_neg (by omega)]
end CombX.Real140
end
section
set_option autoImplicit false
namespace CombX.SubLaw
open OblivRAM OblivRAMLib OblivRAMLib.Machine
open scoped ENNReal
variable {w K : ℕ}
theorem tsum_lower_le_one {α : Type*} (P : PMF α) (R : α → ℝ≥0∞) (hP : ∀ a, R a ≤ P a) :
    ∑' a, R a ≤ 1 := by
  rw [← PMF.tsum_coe P]; exact ENNReal.tsum_le_tsum hP
theorem outer_le_of_lower {α : Type*} (P Q : PMF α) (R : α → ℝ≥0∞) (hP : ∀ a, R a ≤ P a)
    (hQ : ∀ a, R a ≤ Q a) (E : Set α) :
    P.toOuterMeasure E ≤ Q.toOuterMeasure E + (1 - ∑' a, R a) := by
  classical
  have hfin : ∑' a, R a ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_lower_le_one P R hP)
  have hsub : ∑' a, (P a - R a) = 1 - ∑' a, R a := by
    have hc : ∀ a, P a - R a + R a = P a := fun a => tsub_add_cancel_of_le (hP a)
    refine ENNReal.eq_sub_of_add_eq hfin ?_
    rw [← ENNReal.tsum_add]; simp only [hc]; exact PMF.tsum_coe P
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← hsub, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  unfold Set.indicator
  split_ifs
  · calc P a = R a + (P a - R a) := (add_tsub_cancel_of_le (hP a)).symm
      _ ≤ Q a + (P a - R a) := by gcongr; exact hQ a
  · exact zero_le
theorem close_of_lower {α : Type*} (P Q : PMF α) (R : α → ℝ≥0∞) (hP : ∀ a, R a ≤ P a)
    (hQ : ∀ a, R a ≤ Q a) (δ : ℝ) (hδ : 0 ≤ δ) (hR : 1 - ENNReal.ofReal δ ≤ ∑' a, R a) :
    Close P Q δ := by
  have hd : (1 - ∑' a, R a) ≤ ENNReal.ofReal δ := by
    rw [tsub_le_iff_right]
    calc (1 : ℝ≥0∞) ≤ (1 - ENNReal.ofReal δ) + ENNReal.ofReal δ := le_tsub_add
      _ ≤ (∑' a, R a) + ENNReal.ofReal δ := by gcongr
      _ = ENNReal.ofReal δ + ∑' a, R a := add_comm _ _
  have hdt : (1 - ∑' a, R a).toReal ≤ δ := by
    calc (1 - ∑' a, R a).toReal ≤ (ENNReal.ofReal δ).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
      _ = δ := ENNReal.toReal_ofReal hδ
  have hdne : (1 - ∑' a, R a) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have key : ∀ (P Q : PMF α), (∀ a, R a ≤ P a) → (∀ a, R a ≤ Q a) → ∀ E : Set α,
      (P.toOuterMeasure E).toReal ≤ (Q.toOuterMeasure E).toReal + δ := by
    intro P Q hP hQ E
    have hQne : Q.toOuterMeasure E ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe Q]
        exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self E Q a)
    calc (P.toOuterMeasure E).toReal ≤ (Q.toOuterMeasure E + (1 - ∑' a, R a)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hQne, hdne⟩) (outer_le_of_lower P Q R hP hQ E)
      _ = (Q.toOuterMeasure E).toReal + (1 - ∑' a, R a).toReal := ENNReal.toReal_add hQne hdne
      _ ≤ (Q.toOuterMeasure E).toReal + δ := by linarith
  intro E
  rw [abs_le]
  have h1 := key P Q hP hQ E
  have h2 := key Q P hQ hP E
  constructor <;> linarith
theorem bind_lower {α β : Type*} (μ : PMF α) (K : α → PMF β) (R : α → ℝ≥0∞) (hR : ∀ a, R a ≤ μ a)
    (S : α → β → ℝ≥0∞) (hS : ∀ a b, S a b ≤ K a b) (b : β) :
    ∑' a, R a * S a b ≤ μ.bind K b := by
  rw [PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul' (hR a) (hS a b)
theorem tsum_bind_lower {α β : Type*} (R : α → ℝ≥0∞) (S : α → β → ℝ≥0∞) :
    ∑' b, ∑' a, R a * S a b = ∑' a, R a * ∑' b, S a b := by
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => ENNReal.tsum_mul_left
end CombX.SubLaw
end
section
set_option autoImplicit false
namespace CombX.LatGe
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.Roles CombX.RoleMem CombX.BuildPh CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.FictRD CombX.Coarse
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem bin_nf {K n fuel j m s L : ℕ} {M : Machine w K} {Λ : Type} [Fintype Λ] [Nonempty Λ]
    {act : Equiv.Perm (Fin n) → Equiv.Perm Λ}
    {lay : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin m → Option (Fin n)}
    {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
    {θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {te : Trace} {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.BinSpec M Hk fuel j m s L Λ act lay stp ν Z κE θ' Rep te LT)
    (O : Oracle w) (I : Fin n → Elem w) (hI : DistinctKeys I) (hG : OblivHTSpec.GoodC j s (Hk O) I)
    (π : Equiv.Perm (Fin n)) :
    none ∉ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ ⇑π))).support := by
  obtain ⟨μ, h1, -, -⟩ := S.build O I hI hG
  intro hn
  have hmem : none ∈ ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
      M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π)))).support := by
    rw [PMF.mem_support_bind_iff]
    exact ⟨π, by simp [PMF.support_uniformOfFintype], hn⟩
  rw [h1, PMF.support_map] at hmem
  obtain ⟨x, -, hx⟩ := hmem
  cases hx
end CombX.LatGe
end
section
set_option autoImplicit false
namespace CombX.BinsLat
open OblivRAM OblivHT OblivHT2 CombX.Call CombX.BuildG CombX.BuildPh CombX.Loop CombX.SubIn CombX.BinLat CombX.FictBins CombX.Roles CombX.CombSIn CombX.LkB CombX.StashPh
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem bin_build_law2 {K n fuel j m s L : ℕ} {M : Machine w K} {Λ : Type} [Fintype Λ] [Nonempty Λ]
    {act : Equiv.Perm (Fin n) → Equiv.Perm Λ}
    {lay : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin m → Option (Fin n)}
    {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
    {θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {te : Trace} {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.BinSpec M Hk fuel j m s L Λ act lay stp ν Z κE θ' Rep te LT)
    (O : Oracle w) (I : Fin n → Elem w) (hI : DistinctKeys I) (hG : OblivHTSpec.GoodC j s (Hk O) I)
    (d : Regs w K × Mem w × Trace) :
    ∃ μ : PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w K × Mem w),
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
          nfLaw d (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ ⇑π)))) =
        μ.map (fun x => (x.2.2.1, x.2.2.2, x.2.1)) ∧
      μ.map (fun x => (x.1, x.2.1)) =
        (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)) ∧
      ∀ x ∈ μ.support,
        Rep O (lay (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) x.1.1)
          (OblivHTSpec.dropS (OblivHTSpec.placedSet (stp (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I)
            x.1.1)) I) x.2.2.1 x.2.2.2 ∧
        readArrAt (3 * n) m x.2.2.2 =
          placeArr I (stp (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) x.1.1 ∘ ⇑x.1.2) ∧
        ∀ (i : Fin m) (c : Fin 3), x.2.2.2 (3 * n + 3 * i.val + c.val) =
          encElem (placeArr I (stp (OblivHTSpec.hvec (OblivHTSpec.hsh j (Hk O)) I) x.1.1 ∘ ⇑x.1.2) i) c := by
  obtain ⟨μ, h1, h2, h3⟩ := S.build O I hI hG
  refine ⟨μ, ?_, h2, fun x hx => ⟨(h3 x hx).1, (h3 x hx).2,
    CombX.BinSpec.stash_cells S O I hI hG h1 (fun x hx => (h3 x hx).2) x hx⟩⟩
  have e : (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
      nfLaw d (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ ⇑π)))) =
      nfLaw d ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (fun π =>
        M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ ⇑π)))) := by
    unfold nfLaw; rw [PMF.map_bind]
  rw [e, h1]
  unfold nfLaw
  rw [PMF.map_comp]
  rfl
end CombX.BinsLat
end
section
set_option autoImplicit false
open OblivCircuit (Circuit readRecs)
namespace CombX.CombBuild
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Ctl CombX.RouteAll CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.CopyORP SmallX.EmbedR960 PerfORAM CombX.Call CombX.BuildG CombX.BuildPh CombX.Loop CombX.SubIn CombX.BinLat CombX.FictBins CombX.Roles CombX.CombSIn CombX.LkB CombX.StashPh CombX.PileLat CombX.BinsLat CombX.Coarse CombX.PreSub CombX.RoleMem CombX.Real140
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem memF_hi (q : BLP w) (a : ℕ) :
    ∀ (h : List (Res w)) (k : ℕ) (mem : Mem w), q.bA + q.st * (k + h.length) ≤ a →
      memF q k mem h a = mem a := by
  intro h
  induction h with
  | nil => intro k mem _; rfl
  | cons x h ih =>
    intro k mem ha
    simp only [memF]
    simp only [List.length_cons] at ha
    rw [ih (k + 1) _ (by rw [show k + 1 + h.length = k + (h.length + 1) by ring]; exact ha)]
    unfold merge
    rw [if_neg]
    intro hc
    have : q.st * k + q.st ≤ q.st * (k + (h.length + 1)) := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
theorem top_bC (g : BG w) (hg : BGOK g) : g.q.top ≤ g.bC := by
  have := hg.hSpT
  simp only [RL.top, BG.bC]; omega
theorem scr_bC (g : BG w) (hg : BGOK g) : g.q.binA + g.q.st * g.q.B ≤ g.bC := by
  have := top_bC g hg
  simp only [RL.top, RL.ovA, RL.scr] at this ⊢; omega
theorem mTJ_hi (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
    (π : Equiv.Perm (Fin g.q.n)) (t : List ℕ) (ht : t.length = g.q.B) (a : ℕ) (ha : g.bC ≤ a) :
    mTJ g β J π t a = Word.zero w := by
  have h1 := top_bC g hg
  show mT g (mRt g.q β (loadArr (J ∘ ⇑π)) t) a = Word.zero w
  unfold mT merge
  rw [if_neg (by simp only [BG.bC] at ha; omega)]
  rw [mRt_hi g hg β hβ _ t ht a (by omega)]
  unfold loadArr
  rw [dif_neg (by simp only [RL.top] at h1; omega)]
theorem memLat_hi (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B)
    (J : Fin g.q.n → Elem w) (t : List ℕ) (ht : t.length = g.q.B)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    (ϖ : Fin g.qRD.B → Equiv.Perm (Fin g.qRD.μ)) (h : List (Res w)) (hh : h.length = g.q.B)
    (a : ℕ) (ha : g.bC ≤ a) :
    memF g.qBL 0 (memL g β hβ J t Ro xP ϖ) h a = Word.zero w := by
  have h2 := scr_bC g hg
  rw [memF_hi g.qBL a h 0 _ (by show g.q.binA + g.q.st * (0 + h.length) ≤ a; rw [hh, Nat.zero_add]; omega)]
  unfold memL merge
  rw [if_neg (by simp only [BG.bC] at ha; omega)]
  rw [withBins_out g.qRD _ _ a (Or.inr (by show g.q.binA + g.q.st * g.q.B ≤ a; omega))]
  unfold mC
  rw [Zm_ag g _ a (by have := top_bC g hg; simp only [RL.top] at this; omega)]
  exact mTJ_hi g hg β hβ J _ t ht a ha
theorem view180 (g : BG w) {mb cOff : ℕ} (hC : CGeo g mb cOff) (M : Mem w)
    (S : Fin g.q.B → Fin mb → Elem w)
    (hS : ∀ (j : Fin g.q.B) (i : Fin mb) (c : Fin 3),
      M (g.q.binA + g.q.st * j.val + 3 * g.q.μ + 3 * i.val + c.val) = encElem (S j i) c)
    (hz : ∀ a, g.bC ≤ a → M a = Word.zero w) :
    view g.bC g.SpC (mCp g.srcI g.dstI g.NI g.q.binA g.SpI M) = loadArr (combI S) := by
  rw [hC.hsrc, hC.hdst, hC.hNI, hC.hbC]
  exact combS_view g.q.binA cOff g.SpI g.SpC g.q.μ mb g.q.st g.q.B M S hC.hst hC.hcO hC.hSpI
    hC.hSpC hS (fun a h1 _ => hz _ (by rw [hC.hbC]; omega))
end CombX.CombBuild
end
section
set_option autoImplicit false
open OblivCircuit (Circuit readRecs)
namespace CombX.ExpORP
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Ctl CombX.RouteAll CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.CopyORP SmallX.EmbedR960 PerfORAM CombX.Call CombX.BuildG CombX.BuildPh CombX.StashPh CombX.CombSIn
variable {w : ℕ}
noncomputable def mEx (g : BG w) (mem : Mem w) (π₁ π₂ : Equiv.Perm (Fin g.m)) : Mem w :=
  mO (3 * g.q.n + 3 * g.m) (3 * g.m + bsz g.m) g.m
    (mO (3 * g.q.n) (6 * g.m + bsz g.m) g.m (mCp g.srcE g.dstE g.NE (3 * g.q.n) g.SpE mem) π₁) π₂
noncomputable def rF (g : BG w) (r : Regs w 990) (cn : ℕ) : Regs w 990 :=
  finS (ext (ext (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NE))
      (setIdx (fun _ => Word.zero w : Regs w 960) g.o1.length))
      (setIdx (fun _ => Word.zero w : Regs w 960) g.o2.length))
    (cn + 2 * (2 * g.NE) + 2 * g.o1.cost + 2 * g.o2.cost)
theorem lam200_eq (g : BG w) (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    Λ200 g r cn mem =
      (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))).bind fun π₁ =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))).bind fun π₂ =>
          PMF.pure (rF g r cn, mEx g mem π₁ π₂, tF g) := by
  unfold Λ200 Λ220 Λ230 Λ240
  simp only [PMF.map_bind, PMF.pure_map]
  refine congrArg (PMF.bind _) (funext fun π₁ => ?_)
  refine congrArg (PMF.bind _) (funext fun π₂ => ?_)
  rfl
theorem mO_at (b Sp m : ℕ) (hSp : 3 * m ≤ Sp) (M : Mem w) (π : Equiv.Perm (Fin m))
    (i : Fin m) (j : ℕ) (hj : j < 3) :
    mO b Sp m M π (b + 3 * i.val + j) = M (b + 3 * (π i).val + j) := by
  have hi := i.2
  have hπ := (π i).2
  unfold mO merge
  rw [if_pos (by omega)]
  unfold writeRecs
  rw [dif_pos (by omega)]
  have e1 : (b + 3 * i.val + j - b - 0) / 3 = i.val := by omega
  have e2 : (b + 3 * i.val + j - b - 0) % 3 = j := by omega
  simp only [Function.comp_apply, readRecs, view]
  rw [if_pos (by simp only [e1, e2]; omega)]
  have hf : (⟨(b + 3 * i.val + j - b - 0) / 3, by omega⟩ : Fin m) = i := Fin.ext e1
  simp only [hf, e2]
  congr 1
  omega
theorem readArrAt_mO (b Sp m : ℕ) (hSp : 3 * m ≤ Sp) (M : Mem w) (π : Equiv.Perm (Fin m)) :
    readArrAt b m (mO b Sp m M π) = readArrAt b m M ∘ ⇑π := by
  funext i
  unfold readArrAt
  simp only [Function.comp_apply]
  congr 1
  funext j
  rw [show b + 3 * i.val + j.val = b + 3 * i.val + j.val from rfl, mO_at b Sp m hSp M π i j.val j.2]
theorem readArrAt_congr (b m : ℕ) (M M' : Mem w) (h : ∀ a, b ≤ a → a < b + 3 * m → M a = M' a) :
    readArrAt b m M = readArrAt b m M' := by
  funext i
  unfold readArrAt
  congr 1
  funext j
  have := i.2; have := j.2
  exact h _ (by omega) (by omega)
theorem mCp_at (g : BG w) (hg : BGOK g) {pB cB : ℕ} (hE : EGeo g pB cB) (mem : Mem w) (a : ℕ)
    (ha : a < 6 * g.m) :
    mCp g.srcE g.dstE g.NE (3 * g.q.n) g.SpE mem (3 * g.q.n + a) =
      mem (3 * g.q.n + g.srcE a) := by
  have haN : a < g.NE := by rw [hE.hNE]; exact ha
  have hsd := hg.hsdE a haN
  rw [hE.hdst a ha] at hsd
  unfold mCp merge
  rw [if_pos (by omega)]
  have e : 3 * g.q.n + a - 3 * g.q.n = g.dstE a := by rw [hE.hdst a ha]; omega
  rw [e, cpOut_at _ _ _ _ hg.hinjE a haN]
  simp only [view]
  rw [if_pos hsd.1]
theorem mEx_S1 (g : BG w) (hg : BGOK g) {pB cB : ℕ} (hE : EGeo g pB cB) (mem : Mem w)
    (π₁ π₂ : Equiv.Perm (Fin g.m)) :
    readArrAt (3 * g.q.n) g.m (mEx g mem π₁ π₂) = readArrAt pB g.m mem ∘ ⇑π₁ := by
  unfold mEx
  rw [readArrAt_congr _ _ _ _ (fun a _ h2 => mO_frame _ _ _ _ _ _ (Or.inl (by omega))),
    readArrAt_mO _ _ _ (by omega)]
  congr 1
  funext i
  unfold readArrAt
  congr 1
  funext j
  have := i.2; have := j.2
  rw [show 3 * g.q.n + 3 * i.val + j.val = 3 * g.q.n + (3 * i.val + j.val) by ring,
    mCp_at g hg hE mem _ (by omega), hE.hsP _ (by omega)]
  congr 1; ring
theorem mEx_S2 (g : BG w) (hg : BGOK g) {pB cB : ℕ} (hE : EGeo g pB cB) (mem : Mem w)
    (π₁ π₂ : Equiv.Perm (Fin g.m)) :
    readArrAt (3 * g.q.n + 3 * g.m) g.m (mEx g mem π₁ π₂) = readArrAt cB g.m mem ∘ ⇑π₂ := by
  unfold mEx
  rw [readArrAt_mO _ _ _ (by omega)]
  congr 1
  funext i
  unfold readArrAt
  congr 1
  funext j
  have := i.2; have := j.2
  rw [mO_frame _ _ _ _ _ _ (Or.inr (by omega)),
    show 3 * g.q.n + 3 * g.m + 3 * i.val + j.val = 3 * g.q.n + (3 * g.m + (3 * i.val + j.val)) by
      ring,
    mCp_at g hg hE mem _ (by omega), hE.hsC _ (by omega)]
  congr 1; ring
theorem mEx_frame (g : BG w) {pB cB : ℕ} (hE : EGeo g pB cB) (mem : Mem w)
    (π₁ π₂ : Equiv.Perm (Fin g.m)) (a : ℕ) (ha : a < 3 * g.q.n ∨ 3 * g.q.n + 6 * g.m ≤ a) :
    mEx g mem π₁ π₂ a = mem a := by
  unfold mEx
  rw [mO_frame _ _ _ _ _ _ (by omega), mO_frame _ _ _ _ _ _ (by omega)]
  exact mCp_frame _ _ _ _ _ _ _ (fun i hi => by
    rw [hE.hNE] at hi; rw [hE.hdst i hi]; omega)
end CombX.ExpORP
end
section
set_option autoImplicit false
open OblivCircuit (Circuit readRecs)
namespace CombX.BinLift
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Ctl CombX.RouteAll CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.CopyORP SmallX.EmbedR960 PerfORAM CombX.Call CombX.BuildG CombX.BuildPh CombX.Loop CombX.SubIn CombX.BinLat CombX.FictBins CombX.Roles CombX.CombSIn CombX.LkB CombX.StashPh CombX.PileLat CombX.BinsLat CombX.CombBuild
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem loopLaw_map {α β : Type} (κ : List α → PMF α) (τ : List α → α → Trace)
    (κ' : List β → PMF β) (τ' : List β → β → Trace) (f : β → α)
    (hκ : ∀ h, κ (h.map f) = (κ' h).map f) (hτ : ∀ h y, τ (h.map f) (f y) = τ' h y) :
    ∀ k h, loopLaw κ τ k (h.map f) = (loopLaw κ' τ' k h).map (fun p => (p.1.map f, p.2)) := by
  intro k
  induction k with
  | zero => intro h; simp [loopLaw, PMF.pure_map]
  | succ k ih =>
    intro h
    simp only [loopLaw]
    rw [hκ, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun y => ?_)
    simp only [Function.comp_apply]
    rw [show h.map f ++ [f y] = (h ++ [y]).map f by simp, ih, PMF.map_comp, PMF.map_comp, hτ]
    rfl
section bins
variable (g : BG w) (J : Fin g.q.n → Elem w) (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ)
  {jB m : ℕ} {Λ : Type} [Nonempty Λ]
  (μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w))
abbrev LRes (w : ℕ) (Λ : Type) (m : ℕ) := (Λ × Equiv.Perm (Fin m)) × Res w
def resOf (x : (Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w) : Res w :=
  (x.2.2.1, x.2.2.2, x.2.1)
noncomputable def κL (h : List (LRes w Λ m)) : PMF (LRes w Λ m) :=
  if hh : h.length < g.q.B then (μ ⟨h.length, hh⟩).map (fun x => (x.1, resOf x))
  else PMF.pure ((Classical.arbitrary Λ, 1), dRes)
theorem bins_lift (τ : List (Res w) → Res w → Trace) :
    loopLaw (fun h => if hh : h.length < g.q.B then (μ ⟨h.length, hh⟩).map resOf
        else PMF.pure dRes) τ g.q.B [] =
      (loopLaw (κL g μ) (fun h y => τ (h.map Prod.snd) y.2) g.q.B []).map
        (fun p => (p.1.map Prod.snd, p.2)) := by
  have := loopLaw_map (fun h => if hh : h.length < g.q.B then (μ ⟨h.length, hh⟩).map resOf
      else PMF.pure dRes) τ (κL g μ) (fun h y => τ (h.map Prod.snd) y.2) Prod.snd
    (fun h => by
      unfold κL
      simp only [List.length_map]
      split_ifs with hh
      · rw [PMF.map_comp]; rfl
      · rw [PMF.pure_map])
    (fun _ _ => rfl) g.q.B []
  simpa using this
end bins
end CombX.BinLift
end
section
set_option autoImplicit false
namespace CombX.GoodL
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.LatGe CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem cuckoo_nf {K n fuel j m s : ℕ} {M : Machine w K}
    {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {St : (Fin n → Option (OblivHTSpec.Bins j)) → Finset (Fin n)} {tb te : Trace}
    {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.CuckooSpec M Hk fuel j m s Rep St tb te LT)
    (O : Oracle w) (I : Fin n → Elem w) (hI : DistinctKeys I) (hG : OblivHTSpec.GoodC j s (Hk O) I) :
    none ∉ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr I)).support ∧
    ∀ x, some x ∈ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr I)).support →
      x.2.2 = tb := by
  obtain ⟨μ, h1, -⟩ := S.build O I 1 hI hG
  have e : I ∘ ⇑(1 : Equiv.Perm (Fin n)) = I := rfl
  rw [e] at h1
  rw [h1, PMF.support_map]
  constructor
  · rintro ⟨x, _, hx⟩; cases hx
  · rintro x ⟨y, _, hy⟩
    obtain rfl := Option.some.inj hy
    rfl
end CombX.GoodL
end
section
set_option autoImplicit false
namespace CombX.Close140X
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.LatGe CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.Close140 SmallX.EmbedR960 CombX.Wrap
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
theorem close_mix {Ω γ : Type*} (W : PMF Ω) (P Q : Ω → PMF γ) (R : Ω → γ → ℝ≥0∞)
    (hP : ∀ ω z, R ω z ≤ P ω z) (hQ : ∀ ω z, R ω z ≤ Q ω z) (d : Ω → ℝ≥0∞)
    (hd : ∀ ω, 1 - ∑' z, R ω z ≤ d ω) (δ : ℝ) (hδ : 0 ≤ δ)
    (hW : ∑' ω, W ω * d ω ≤ ENNReal.ofReal δ) :
    Close (W.bind P) (W.bind Q) δ := by
  refine SubLaw.close_of_lower _ _ (fun z => ∑' ω, W ω * R ω z)
    (SubLaw.bind_lower W P W (fun _ => le_rfl) R hP)
    (SubLaw.bind_lower W Q W (fun _ => le_rfl) R hQ) δ hδ ?_
  rw [SubLaw.tsum_bind_lower]
  set m : Ω → ℝ≥0∞ := fun ω => ∑' z, R ω z with hm
  have hm1 : ∀ ω, m ω ≤ 1 := fun ω => SubLaw.tsum_lower_le_one (P ω) (R ω) (hP ω)
  have hsum : ∑' ω, W ω * m ω + ∑' ω, W ω * (1 - m ω) = 1 := by
    have h1 : ∀ ω, m ω + (1 - m ω) = 1 := fun ω => add_tsub_cancel_of_le (hm1 ω)
    rw [← ENNReal.tsum_add]
    simp only [← mul_add, h1, mul_one]
    exact PMF.tsum_coe W
  have hfin : ∑' ω, W ω * (1 - m ω) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hsum)
  have hdef : ∑' ω, W ω * (1 - m ω) ≤ ENNReal.ofReal δ :=
    le_trans (ENNReal.tsum_le_tsum fun ω => mul_le_mul_of_nonneg_left (hd ω) zero_le) hW
  have e : ∑' ω, W ω * m ω = 1 - ∑' ω, W ω * (1 - m ω) :=
    ENNReal.eq_sub_of_add_eq hfin hsum
  rw [e]
  exact tsub_le_tsub_left hdef 1
theorem deficit_le {X : Type*} (u : PMF X) (a : X → ℝ≥0∞) (ha : ∀ x, a x ≤ 1) :
    1 - ∑' x, u x * a x ≤ ∑' x, u x * (1 - a x) := by
  have h1 : ∀ x, a x + (1 - a x) = 1 := fun x => add_tsub_cancel_of_le (ha x)
  rw [tsub_le_iff_right, add_comm, ← ENNReal.tsum_add]
  simp only [← mul_add, h1, mul_one]
  rw [PMF.tsum_coe]
theorem close_mix2 {A Ω γ : Type*} [Fintype Ω] [Nonempty Ω] (Wa : PMF A) (P Q : A → Ω → PMF γ)
    (R : A → Ω → γ → ℝ≥0∞) (hP : ∀ a O z, R a O z ≤ P a O z) (hQ : ∀ a O z, R a O z ≤ Q a O z)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hd : ∀ a, ∑' O, (PMF.uniformOfFintype Ω) O * (1 - ∑' z, R a O z) ≤ ENNReal.ofReal δ) :
    Close (Wa.bind fun a => (PMF.uniformOfFintype Ω).bind (P a))
      (Wa.bind fun a => (PMF.uniformOfFintype Ω).bind (Q a)) δ := by
  set u := PMF.uniformOfFintype Ω
  refine close_mix Wa (fun a => u.bind (P a)) (fun a => u.bind (Q a))
    (fun a z => ∑' O, u O * R a O z)
    (fun a z => SubLaw.bind_lower u (P a) u (fun _ => le_rfl) (R a) (hP a) z)
    (fun a z => SubLaw.bind_lower u (Q a) u (fun _ => le_rfl) (R a) (hQ a) z)
    (fun a => ∑' O, u O * (1 - ∑' z, R a O z)) (fun a => ?_) δ hδ ?_
  · rw [SubLaw.tsum_bind_lower]
    exact deficit_le u _ fun O => SubLaw.tsum_lower_le_one (P a O) (R a O) (hP a O)
  · calc ∑' a, Wa a * ∑' O, u O * (1 - ∑' z, R a O z) ≤ ∑' a, Wa a * ENNReal.ofReal δ :=
          ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (hd a) zero_le
      _ = ENNReal.ofReal δ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem unif_outer {α : Type*} [Fintype α] [Nonempty α] (E : α → Prop) :
    (PMF.uniformOfFintype α).toOuterMeasure {a | E a} = ENNReal.ofReal (uprob E) := by
  rw [← uniform_prob_eq E, ENNReal.ofReal_toReal]
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe (PMF.uniformOfFintype α)]
  exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a
theorem sum_ind {α : Type*} (u : PMF α) (E : α → Prop) [DecidablePred E] :
    ∑' a, u a * (if E a then 0 else 1) = u.toOuterMeasure {a | ¬ E a} := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun a => ?_
  by_cases h : E a <;> simp [h]
end CombX.Close140X
end
section
set_option autoImplicit false
open OblivCircuit (Circuit readRecs)
namespace CombX.HybRep
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Ctl CombX.RouteAll CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.CopyORP SmallX.EmbedR960 PerfORAM CombX.Call CombX.BuildG CombX.BuildPh CombX.StashPh CombX.CombSIn CombX.BinLat CombX.CombBuild CombX.ExpORP
variable {w : ℕ}
section hyb
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  (Ro : Fin g.q.n → CombX.Roles.Role g.q.n g.q.B g.q.μ)
noncomputable def mH (xP : Mem w) (h : List (Res w)) (xC : Mem w) (π₁ π₂ : Equiv.Perm (Fin g.m)) :
    Mem w :=
  mEx g (merge g.bC g.SpC (mCp g.srcI g.dstI g.NI g.q.binA g.SpI
    (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) h)) xC) π₁ π₂
variable (hg : BGOK g) {mb cOff : ℕ} (hC : CGeo g mb cOff) {pB cB : ℕ} (hE : EGeo g pB cB)
  (xP : Mem w) (h : List (Res w)) (hl : h.length = g.q.B) (xC : Mem w) (π₁ π₂ : Equiv.Perm (Fin g.m))
include hg in
theorem nm_binA : 3 * g.q.n + 6 * g.m ≤ g.q.binA := by
  have := zr_binA g hg; simp only [BG.zA] at this; omega
include hg hE in
theorem mH_hi (a : ℕ) (ha : g.q.binA ≤ a) :
    mH g β hβ J t Ro xP h xC π₁ π₂ a =
      merge g.bC g.SpC (mCp g.srcI g.dstI g.NI g.q.binA g.SpI
        (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) h)) xC a := by
  unfold mH
  exact mEx_frame g hE _ π₁ π₂ a (Or.inr (by have := nm_binA g hg; omega))
include hg hE hC hl in
theorem mH_pile (a : ℕ) (ha : a < g.SpP) :
    mH g β hβ J t Ro xP h xC π₁ π₂ (g.q.ovA + a) = xP a := by
  have h1 := binA_ovA g
  rw [mH_hi g β hβ J t Ro hg hE xP h xC π₁ π₂ _ (by omega)]
  unfold merge
  rw [if_neg (by simp only [BG.bC]; omega)]
  rw [mCp_frame _ _ _ _ _ _ _ (fun i _ => by
    rw [hC.hdst]; unfold dstC; have := hC.hbC; simp only [BG.bC] at this; omega)]
  rw [memF_hi g.qBL _ h 0 _ (by
    show g.q.binA + g.q.st * (0 + h.length) ≤ g.q.ovA + a
    rw [hl, Nat.zero_add]; simp only [RL.ovA, RL.scr]; omega)]
  unfold memL merge
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
include hg hE hC hl in
theorem mH_bin (j : ℕ) (hj : j < g.q.B) (a : ℕ) (ha : a < g.q.st) :
    mH g β hβ J t Ro xP h xC π₁ π₂ (g.q.binA + g.q.st * j + a) = (h[j]'(by rw [hl]; exact hj)).2.1 a := by
  have hle : g.q.st * j + g.q.st ≤ g.q.st * g.q.B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have h2 := scr_bC g hg
  rw [mH_hi g β hβ J t Ro hg hE xP h xC π₁ π₂ _ (by omega)]
  unfold merge
  rw [if_neg (by omega)]
  rw [mCp_frame _ _ _ _ _ _ _ (fun i _ => by
    rw [hC.hdst]; unfold dstC; have := hC.hbC; omega)]
  exact memF_at g.qBL _ h j (by rw [hl]; exact hj) a ha
include hg hE in
theorem mH_combS (a : ℕ) (ha : a < g.SpC) :
    mH g β hβ J t Ro xP h xC π₁ π₂ (g.bC + a) = xC a := by
  have h1 := binA_ovA g
  have h2 := ovA_bC g
  rw [mH_hi g β hβ J t Ro hg hE xP h xC π₁ π₂ _ (by omega)]
  unfold merge
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
include hg hE hC hl in
theorem view_hyb_P : view g.q.ovA g.SpP (mH g β hβ J t Ro xP h xC π₁ π₂) = view 0 g.SpP xP := by
  funext a; simp only [view]; split_ifs with ha
  · rw [Nat.zero_add]; exact mH_pile g β hβ J t Ro hg hC hE xP h hl xC π₁ π₂ a ha
  · rfl
include hg hE hC hl in
theorem view_hyb_B (j : ℕ) (hj : j < g.q.B) :
    view (g.q.binA + j * g.q.st) g.q.st (mH g β hβ J t Ro xP h xC π₁ π₂) =
      view 0 g.q.st (h[j]'(by rw [hl]; exact hj)).2.1 := by
  funext a; simp only [view]; split_ifs with ha
  · rw [Nat.zero_add, Nat.mul_comm j]
    exact mH_bin g β hβ J t Ro hg hC hE xP h hl xC π₁ π₂ j hj a ha
  · rfl
include hg hE in
theorem view_hyb_C : view g.bC g.SpC (mH g β hβ J t Ro xP h xC π₁ π₂) = view 0 g.SpC xC := by
  funext a; simp only [view]; split_ifs with ha
  · rw [Nat.zero_add]; exact mH_combS g β hβ J t Ro hg hE xP h xC π₁ π₂ a ha
  · rfl
include hg hE hC hl in
theorem lkInv_hyb (p : LkP w)
    (hbP : p.bP = g.q.ovA) (hSP : p.SpP = g.SpP) (hbB : p.bB = g.q.binA) (hSB : p.SpB = g.q.st)
    (hpB : p.B = g.q.B) (hbC : p.bC = g.bC) (hSC : p.SpC = g.SpC) {nP nB LB nC : ℕ}
    (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (O : Oracle w)
    (XP : Fin nP → Elem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (X : Fin p.B → Fin nB → Elem w)
    (XC : Fin nC → Elem w)
    (hP : RepP O XP (fun _ => Word.zero w) (view 0 g.SpP xP))
    (hB : ∀ (u : Fin p.B), RepB O (ℓ u) (X u) (fun _ => Word.zero w)
      (view 0 g.q.st (h[u.val]'(by rw [hl, ← hpB]; exact u.2)).2.1))
    (hCR : RepC O XC (fun _ => Word.zero w) (view 0 g.SpC xC)) :
    LkInv p RepP RepB RepC O XP ℓ X XC (mH g β hβ J t Ro xP h xC π₁ π₂) := by
  refine ⟨?_, fun u => ?_, ?_⟩
  · rw [hbP, hSP, view_hyb_P g β hβ J t Ro hg hC hE xP h hl xC π₁ π₂]; exact hP
  · have hu : u.val < g.q.B := hpB ▸ u.2
    rw [hbB, hSB, view_hyb_B g β hβ J t Ro hg hC hE xP h hl xC π₁ π₂ u.val hu]; exact hB u
  · rw [hbC, hSC, view_hyb_C g β hβ J t Ro hg hE xP h xC π₁ π₂]; exact hCR
include hg hE in
theorem mH_S1 : readArrAt (3 * g.q.n) g.m (mH g β hβ J t Ro xP h xC π₁ π₂) =
    readArrAt pB g.m (merge g.bC g.SpC (mCp g.srcI g.dstI g.NI g.q.binA g.SpI
      (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) h)) xC) ∘ ⇑π₁ :=
  mEx_S1 g hg hE _ π₁ π₂
include hg hE in
theorem mH_S2 : readArrAt (3 * g.q.n + 3 * g.m) g.m (mH g β hβ J t Ro xP h xC π₁ π₂) =
    readArrAt cB g.m (merge g.bC g.SpC (mCp g.srcI g.dstI g.NI g.q.binA g.SpI
      (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) h)) xC) ∘ ⇑π₂ :=
  mEx_S2 g hg hE _ π₁ π₂
include hg hE hC hl in
theorem mH_S1' (nP : ℕ) (hpB : pB = g.q.ovA + 3 * nP) (hsz : 3 * nP + 3 * g.m ≤ g.SpP) :
    readArrAt (3 * g.q.n) g.m (mH g β hβ J t Ro xP h xC π₁ π₂) = readArrAt (3 * nP) g.m xP ∘ ⇑π₁ := by
  rw [mH_S1 g β hβ J t Ro hg hE xP h xC π₁ π₂]
  congr 1
  funext i
  unfold readArrAt
  congr 1
  funext j
  have := i.2; have := j.2; have := binA_ovA g
  rw [← mH_hi g β hβ J t Ro hg hE xP h xC π₁ π₂ _ (by omega), hpB,
    show g.q.ovA + 3 * nP + 3 * i.val + j.val = g.q.ovA + (3 * nP + 3 * i.val + j.val) by ring,
    mH_pile g β hβ J t Ro hg hC hE xP h hl xC π₁ π₂ _ (by omega)]
include hg hE in
theorem mH_S2' (nC : ℕ) (hcB : cB = g.bC + 3 * nC) (hsz : 3 * nC + 3 * g.m ≤ g.SpC) :
    readArrAt (3 * g.q.n + 3 * g.m) g.m (mH g β hβ J t Ro xP h xC π₁ π₂) =
      readArrAt (3 * nC) g.m xC ∘ ⇑π₂ := by
  rw [mH_S2 g β hβ J t Ro hg hE xP h xC π₁ π₂]
  congr 1
  funext i
  unfold readArrAt
  congr 1
  funext j
  have := i.2; have := j.2; have := binA_ovA g; have := ovA_bC g
  rw [← mH_hi g β hβ J t Ro hg hE xP h xC π₁ π₂ _ (by omega), hcB,
    show g.bC + 3 * nC + 3 * i.val + j.val = g.bC + (3 * nC + 3 * i.val + j.val) by ring,
    mH_combS g β hβ J t Ro hg hE xP h xC π₁ π₂ _ (by omega)]
end hyb
end CombX.HybRep
end
section
set_option autoImplicit false
namespace CombX.ExtHyb
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.BuildPh CombX.Loop CombX.BuildG CombX.ExtG SmallX
variable {w : ℕ}
noncomputable def κX {LB : ℕ} {Z : Type} (B : ℕ) (κE : (Fin LB → Bool) → PMF Z) (te : Trace)
    (mk : Fin B → Fin LB → Bool) (gB : Fin B → Z → Regs w 960 × Mem w) (h : List (Res w)) :
    PMF (Res w) :=
  if hh : h.length < B then
    (κE (mk ⟨h.length, hh⟩)).map fun z => ((gB ⟨h.length, hh⟩ z).1, (gB ⟨h.length, hh⟩ z).2, te)
  else PMF.pure dRes
theorem cnB_const (c0 : ℕ) (t : Trace) (h : List (Res w)) (hh : ∀ x ∈ h, x.2.2 = t) :
    cnB c0 h = c0 + h.length * t.length := by
  unfold cnB
  congr 1
  rw [List.map_congr_left (g := fun _ => t.length) (fun x hx => by rw [hh x hx]), List.map_const',
    List.sum_replicate, smul_eq_mul]
theorem nfLaw_map_some {X Y : Type} (d : X) (μ : PMF Y) (f : Y → X) :
    nfLaw d (μ.map fun y => some (f y)) = μ.map f := by
  unfold nfLaw; rw [PMF.map_comp]; rfl
theorem nfLaw_pure_some {X : Type} (d x : X) : nfLaw d (PMF.pure (some x)) = PMF.pure x := by
  unfold nfLaw; rw [PMF.pure_map]; rfl
theorem bind_congr_supp {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha]; simp
section ext
variable (O : Oracle w) (e : EG w)
variable {nP jP fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [iF : Fintype Λ₁] [iN : Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
theorem view_bin_pre (mem mP : Mem w) (h : List (Res w)) (j : ℕ) (hj : h.length ≤ j)
    (hjB : j < e.g.q.B) :
    view (e.g.q.binA + e.g.q.st * j) e.g.q.st (memF e.qBE 0 (merge e.g.q.ovA e.g.SpP mem mP) h) =
      view (e.g.q.binA + j * e.g.q.st) e.g.q.st mem := by
  have hle : e.g.q.st * j + e.g.q.st ≤ e.g.q.st * e.g.q.B := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hjB
  have hhj : e.g.q.st * h.length ≤ e.g.q.st * j := Nat.mul_le_mul_left _ hj
  have h1 := CombX.LkB.bins_ovA e.g
  funext a
  simp only [view]
  split_ifs with ha
  · rw [memF_frame_hi e.qBE _ h 0 _ (by
      show e.g.q.binA + e.g.q.st * (0 + h.length) ≤ e.g.q.binA + e.g.q.st * j + a
      rw [Nat.zero_add]; omega)]
    unfold merge
    rw [if_neg (by omega), Nat.mul_comm j]
  · rfl
theorem view_combS_post (mem mP : Mem w) (h : List (Res w)) (hh : h.length ≤ e.g.q.B) :
    view e.g.bC e.g.SpC (memF e.qBE 0 (merge e.g.q.ovA e.g.SpP mem mP) h) =
      view e.g.bC e.g.SpC mem := by
  have hhj : e.g.q.st * h.length ≤ e.g.q.st * e.g.q.B := Nat.mul_le_mul_left _ hh
  have h1 := CombX.LkB.bins_ovA e.g
  have h2 := ovA_bC e.g
  funext a
  simp only [view]
  split_ifs with ha
  · rw [memF_frame_hi e.qBE _ h 0 _ (by
      show e.g.q.binA + e.g.q.st * (0 + h.length) ≤ e.g.bC + a
      rw [Nat.zero_add]; omega)]
    unfold merge
    rw [if_neg (by simp only [BG.bC]; omega)]
  · rfl
variable (SP : LkX e.g.MP e.fuPe jP HP RepP teP LTP)
  (SB : CombX.SpecB2 e.g.MB e.fuBe jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
  (SC : LkX e.g.MC e.fuCe jC HC RepC teC LTC)
  (XP : Fin nP → Elem w) (ℓ : Fin e.g.q.B → Fin LB → Option (Fin nB))
  (X : Fin e.g.q.B → Fin nB → Elem w) (XC : Fin nC → Elem w) (mem : Mem w)
  (hRP : RepP O XP (fun _ => Word.zero w) (view e.g.q.ovA e.g.SpP mem))
  (hRB : ∀ u : Fin e.g.q.B, RepB O (ℓ u) (X u) (fun _ => Word.zero w)
    (view (e.g.q.binA + u * e.g.q.st) e.g.q.st mem))
  (hRC : RepC O XC (fun _ => Word.zero w) (view e.g.bC e.g.SpC mem))
include SP SB SC hRP hRB hRC in
theorem ext_hyb (hC : e.g.C < 2 ^ w * 2 ^ w)
    (htP : ∀ a ∈ teP, a.2 < e.g.SpP) (htB : ∀ a ∈ teB, a.2 < e.g.q.st)
    (htC : ∀ a ∈ teC, a.2 < e.g.SpC) (cn : ℕ)
    (hcn : cn + teP.length + e.g.q.B * teB.length + teC.length + K330 e < e.g.C) :
    ∃ (rP : Regs w 960) (mP : Mem w) (gB : Fin e.g.q.B → Z → Regs w 960 × Mem w)
      (rC : Regs w 960) (mC : Mem w),
      readArr nP mP = XP ∧
      (∀ u, ∀ z ∈ (κE (marks (ℓ u) (X u))).support,
        readArr nB (gB u z).2 = outArr (ℓ u) (X u) (θ' (marks (ℓ u) (X u)) z)) ∧
      readArr nC mC = XC ∧
      G300 O e cn mem ∧
      ∀ r : Regs w 990, Λ300 O e r cn mem =
        ((loopLaw (κX e.g.q.B κE teB (fun u => marks (ℓ u) (X u)) gB) (τB e.qBE) e.g.q.B []).bind
          fun p => ((Λ330 e (ext (baseB (ext r rP) p.1) rC) (cnB (cn + teP.length) p.1 + teC.length)
            (merge e.g.bC e.g.SpC (memF e.qBE 0 (merge e.g.q.ovA e.g.SpP mem mP) p.1) mC)).map
              (addT (relT e.g.bC teC))).map (addT p.2)).map (addT (relT e.g.q.ovA teP)) := by
  obtain ⟨rP, mP, hrunP, hreadP⟩ := SP.extract O XP _ _ hRP
  obtain ⟨rC, mC, hrunC, hreadC⟩ := SC.extract O XC _ _ hRC
  choose gB hrunB hreadB using fun u => SB.extract O (ℓ u) (X u) _ _ (hRB u)
  set mem' := merge e.g.q.ovA e.g.SpP mem mP with hmem'
  set κ := κX e.g.q.B κE teB (fun u => marks (ℓ u) (X u)) gB with hκ
  have ePE : runPE O e mem = PMF.pure (some (rP, mP, teP)) := hrunP
  have eBE : ∀ h : List (Res w), (hh : h.length < e.g.q.B) →
      runBE O e mem' h = (κE (marks (ℓ ⟨h.length, hh⟩) (X ⟨h.length, hh⟩))).map
        (fun z => some ((gB ⟨h.length, hh⟩ z).1, (gB ⟨h.length, hh⟩ z).2, teB)) := by
    intro h hh
    unfold runBE
    rw [view_bin_pre e mem mP h h.length le_rfl hh]
    exact hrunB ⟨h.length, hh⟩
  have eκ : ∀ h : List (Res w), h.length < e.g.q.B → κB e.qBE O mem' h = κ h := by
    intro h hh
    unfold κB
    have := eBE h hh
    unfold runBE at this
    show nfLaw dRes (e.g.MB.run O e.fuBe We
      (view (e.g.q.binA + e.g.q.st * h.length) e.g.q.st (memF e.qBE 0 mem' h))) = κ h
    rw [this, nfLaw_map_some, hκ]
    unfold κX; rw [dif_pos hh]
  have eL : loopLaw (κB e.qBE O mem') (τB e.qBE) e.g.q.B [] = loopLaw κ (τB e.qBE) e.g.q.B [] :=
    CombX.LoopPi.loopLaw_congr _ _ _ _ e.g.q.B [] fun h _ hh => ⟨eκ h (by simpa using hh), rfl⟩
  have eCE : ∀ h : List (Res w), h.length ≤ e.g.q.B →
      runCE O e (memF e.qBE 0 mem' h) = PMF.pure (some (rC, mC, teC)) := by
    intro h hh
    unfold runCE
    rw [view_combS_post e mem mP h hh]
    exact hrunC
  have hinv : ∀ p ∈ (loopLaw κ (τB e.qBE) e.g.q.B []).support,
      p.1.length = e.g.q.B ∧ ∀ x ∈ p.1, x.2.2 = teB := by
    intro p hp
    refine ⟨by rw [loopLaw_length _ _ _ _ p hp]; simp, ?_⟩
    refine CombX.LkB.loopLaw_inv κ (τB e.qBE) (fun h => ∀ x ∈ h, x.2.2 = teB) e.g.q.B
      (fun h x hQ hh hx => ?_) e.g.q.B [] p (by simp) (by simp) hp
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hQ y hy
    · rw [List.mem_singleton] at hy; subst hy
      rw [hκ] at hx; unfold κX at hx; rw [dif_pos hh, PMF.support_map] at hx
      obtain ⟨z, -, rfl⟩ := hx; rfl
  have hmul : ∀ k, k < e.g.q.B → k * teB.length + teB.length ≤ e.g.q.B * teB.length := by
    intro k hk
    have := Nat.mul_le_mul_right teB.length (Nat.succ_le_of_lt hk)
    rw [Nat.succ_mul] at this; exact this
  refine ⟨rP, mP, gB, rC, mC, hreadP, fun u z hz => hreadB u z hz, hreadC, ?_, ?_⟩
  ·
    refine ⟨by rw [ePE]; simp, fun x hx => ?_⟩
    rw [ePE, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hx
    subst hx
    dsimp only
    refine ⟨htP, by omega, ?_, ?_⟩
    ·
      refine ⟨fun h => h.length ≤ e.g.q.B ∧ ∀ x ∈ h, x.2.2 = teB, ⟨by simp, by simp⟩,
        fun h hR hh => ?_⟩
      rw [eBE h hh]
      have hcn' := cnB_const (cn + teP.length) teB h hR.2
      have hm := hmul h.length hh
      refine ⟨by simp, by omega, fun x hx => ?_⟩
      rw [PMF.support_map] at hx
      obtain ⟨z, -, hz⟩ := hx
      rw [Option.some.injEq] at hz; subst hz
      refine ⟨htB, by dsimp only; omega, by simp only [List.length_append, List.length_singleton]; omega,
        fun y hy => ?_⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact hR.2 y hy
      · rw [List.mem_singleton] at hy; subst hy; rfl
    · intro p hp
      rw [eL] at hp
      obtain ⟨hl, hte⟩ := hinv p hp
      have hcn' := cnB_const (cn + teP.length) teB p.1 hte
      rw [hl] at hcn'
      refine ⟨by omega, by rw [eCE p.1 hl.le]; simp, fun x hx => ?_⟩
      rw [eCE p.1 hl.le, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq] at hx
      subst hx
      exact ⟨htC, by dsimp only; omega⟩
  · intro r
    unfold Λ300
    rw [ePE, nfLaw_pure_some, PMF.pure_bind]
    dsimp only
    unfold Λ310
    rw [eL]
    congr 1
    refine bind_congr_supp _ _ _ fun p hp => ?_
    unfold Λ320
    rw [eCE p.1 (hinv p hp).1.le, nfLaw_pure_some, PMF.pure_bind]
theorem reps_of_lkInv (p : LkP w) {nP nB LB nC : ℕ}
    {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
    {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
    {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
    (hbP : p.bP = e.g.q.ovA) (hSP : p.SpP = e.g.SpP) (hbB : p.bB = e.g.q.binA)
    (hSB : p.SpB = e.g.q.st) (hpB : p.B = e.g.q.B) (hbC : p.bC = e.g.bC) (hSC : p.SpC = e.g.SpC)
    (XP : Fin nP → Elem w) (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (X : Fin p.B → Fin nB → Elem w)
    (XC : Fin nC → Elem w) (mem : Mem w) (hI : LkInv p RepP RepB RepC O XP ℓ X XC mem) :
    RepP O XP (fun _ => Word.zero w) (view e.g.q.ovA e.g.SpP mem) ∧
    (∀ u : Fin e.g.q.B, RepB O (ℓ (Fin.cast hpB.symm u)) (X (Fin.cast hpB.symm u))
      (fun _ => Word.zero w) (view (e.g.q.binA + u * e.g.q.st) e.g.q.st mem)) ∧
    RepC O XC (fun _ => Word.zero w) (view e.g.bC e.g.SpC mem) := by
  obtain ⟨h1, h2, h3⟩ := hI
  refine ⟨by rw [← hbP, ← hSP]; exact h1, fun u => ?_, by rw [← hbC, ← hSC]; exact h3⟩
  have := h2 (Fin.cast hpB.symm u)
  rw [hbB, hSB] at this
  exact this
include SP SB SC hRP hRB hRC in
theorem extract_hyb {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
    {ctl0 : Regs w 990 → Op w 990} (hc : ECtl e P ctl0) (he : EGOK e)
    (htP : ∀ a ∈ teP, a.2 < e.g.SpP) (htB : ∀ a ∈ teB, a.2 < e.g.q.st)
    (htC : ∀ a ∈ teC, a.2 < e.g.SpC) (s0 : Regs w 990) (hs0 : pcv s0 = 0) (hd : dn s0 = false)
    (hcmd : s0 0 = wd w 2) (hz : ZX e mem)
    (hcn : cnt s0 + teP.length + e.g.q.B * teB.length + teC.length + K330 e < e.g.C) :
    ∃ (rP : Regs w 960) (mP : Mem w) (gB : Fin e.g.q.B → Z → Regs w 960 × Mem w)
      (rC : Regs w 960) (mC : Mem w),
      readArr nP mP = XP ∧
      (∀ u, ∀ z ∈ (κE (marks (ℓ u) (X u))).support,
        readArr nB (gB u z).2 = outArr (ℓ u) (X u) (θ' (marks (ℓ u) (X u)) z)) ∧
      readArr nC mC = XC ∧
      (gM P dn Cm Sm ctl0).run O (1 + F300 e) s0 mem =
        (((loopLaw (κX e.g.q.B κE teB (fun u => marks (ℓ u) (X u)) gB) (τB e.qBE) e.g.q.B []).bind
          fun p => ((Λ330 e (ext (baseB (ext s0 rP) p.1) rC)
            (cnB (cnt s0 + teP.length) p.1 + teC.length)
            (merge e.g.bC e.g.SpC (memF e.qBE 0 (merge e.g.q.ovA e.g.SpP mem mP) p.1) mC)).map
              (addT (relT e.g.bC teC))).map (addT p.2)).map (addT (relT e.g.q.ovA teP))).map some := by
  obtain ⟨rP, mP, gB, rC, mC, h1, h2, h3, hG, hL⟩ :=
    ext_hyb O e SP SB SC XP ℓ X XC mem hRP hRB hRC he.hC htP htB htC (cnt s0) hcn
  refine ⟨rP, mP, gB, rC, mC, h1, h2, h3, ?_⟩
  rw [extract_eq (Cm := Cm) (Sm := Sm) O e hc he s0 hs0 hd hcmd mem hz hG, hL s0]
end ext
end CombX.ExtHyb
end
section
set_option autoImplicit false
namespace CombX.HybQ
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.LatGe CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn SmallX.EmbedR960 CombX.Wrap CombX.ExpORP CombX.HybRep CombX.ExtG CombX.PostJunk
open OblivCircuit (Rec readRecs Circuit)
variable {w : ℕ}
variable {Hk HP HB HC : Oracle w → Oracle w}
theorem rF_state (hw : 16 ≤ w) (g : BG w) (r : Regs w 990) (cn : ℕ) :
    pcv (rF g r cn) = 0 ∧ cnt (rF g r cn) = 0 := by
  unfold rF finS
  refine ⟨?_, cnt_setCnt _ _ (Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w))⟩
  rw [pcv_setCnt]; exact pcv_setPc hw _ (by norm_num)
theorem closed_load {K N : ℕ} (M : Machine w K) (O : Oracle w) (f : ℕ) (r : Regs w K)
    (I : Fin N → Elem w) (Sp : ℕ) (hN : 3 * N ≤ Sp) (x : Regs w K × Mem w × Trace)
    (hx : some x ∈ (M.run O f r (loadArr I)).support) (ht : ∀ e ∈ x.2.2, e.2 < Sp) :
    view 0 Sp x.2.1 = x.2.1 := by
  funext a
  simp only [view, Nat.zero_add]
  split_ifs with ha
  · rfl
  · rw [run_frame M O f r _ x.1 x.2.1 x.2.2 hx a (fun e he _ => by have := ht e he; omega)]
    unfold loadArr; rw [dif_neg (by omega)]
theorem lift_inv (g : BG w) {Λ : Type} [Nonempty Λ] {m : ℕ}
    (μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w))
    (Φ : Fin g.q.B → LRes w Λ m → Prop)
    (hΦ : ∀ j, ∀ x ∈ (μ j).support, Φ j (x.1, resOf x))
    (τ' : List (LRes w Λ m) → LRes w Λ m → Trace) (p : List (LRes w Λ m) × Trace)
    (hp : p ∈ (loopLaw (κL g μ) τ' g.q.B []).support) :
    ∃ hl : p.1.length = g.q.B, ∀ j : Fin g.q.B, Φ j (p.1[j.val]'(by rw [hl]; exact j.2)) := by
  have hl := loopLaw_length _ τ' g.q.B [] p hp
  simp only [List.length_nil, Nat.zero_add] at hl
  refine ⟨hl, ?_⟩
  have hQ := loopLaw_inv _ τ' (fun h => ∀ k (hk : k < h.length) (hkB : k < g.q.B),
      Φ ⟨k, hkB⟩ (h[k]'hk)) g.q.B
    (fun h x hh hlt hx => by
      intro k hk hkB
      have hk2 : k < h.length + 1 := by simpa using hk
      rcases Nat.lt_or_ge k h.length with hk' | hk'
      · rw [List.getElem_append_left hk']
        exact hh k hk' hkB
      · have hke : k = h.length := by omega
        subst hke
        have ex : (h ++ [x])[h.length]'(by simp) = x := by simp
        rw [ex]
        unfold κL at hx
        rw [dif_pos hlt, PMF.support_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hΦ ⟨h.length, hlt⟩ y hy)
    g.q.B [] p (by simp) (fun k hk => by simp at hk) hp
  intro j
  exact hQ j.val (by rw [hl]; exact j.2) j.2
section bins
variable (g : BG w) (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J)
  (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) {jB m s L : ℕ} {Λ : Type} [Fintype Λ] [Nonempty Λ]
  {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
  (O : Oracle w) (hG : ∀ j : Fin g.q.B, OblivHTSpec.GoodC jB s (HB O) (Xb g J Ro j))
def BF (j : Fin g.q.B) (x : (Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w) : Prop :=
  Rep O (lay (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro j)) x.1.1)
      (OblivHTSpec.dropS (OblivHTSpec.placedSet
        (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J Ro j)) x.1.1)) (Xb g J Ro j))
      x.2.2.1 x.2.2.2 ∧
    (∀ (i : Fin m) (c : Fin 3), x.2.2.2 (3 * g.q.μ + 3 * i.val + c.val) =
      encElem (stS g J Ro (stp := stp) (HB O) x.1.1 x.1.2 j i) c) ∧
    view 0 g.q.st x.2.2.2 = x.2.2.2
include hJ S hG in
theorem bins_law2 (hν : ∀ tr ∈ ν.support, ∀ e ∈ tr, e.2 < g.q.st) (hst : 3 * g.q.μ ≤ g.q.st)
    (τ : List (Res w) → Res w → Trace) :
    ∃ μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w),
      (∀ j, (μ j).map (fun x => (x.1, x.2.1)) =
          (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)) ∧
        ∀ x ∈ (μ j).support, BF g J Ro (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) O j x) ∧
      loopLaw (fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind (KB g J O Ro h))
          τ g.q.B [] =
        loopLaw (fun h => if hh : h.length < g.q.B then
            (μ ⟨h.length, hh⟩).map (fun x => (x.2.2.1, x.2.2.2, x.2.1)) else PMF.pure dRes)
          τ g.q.B [] := by
  have hex : ∀ j : Fin g.q.B, ∃ μ : PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w),
      (PMF.uniformOfFintype (Equiv.Perm (Fin g.q.μ))).bind (fun π =>
          nfLaw dRes (g.MB.run O g.fuBn (setIn (fun _ => Word.zero w) buildCmd)
            (loadArr (Xb g J Ro j ∘ ⇑π)))) = μ.map (fun x => (x.2.2.1, x.2.2.2, x.2.1)) ∧
      μ.map (fun x => (x.1, x.2.1)) =
          (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t)) ∧
      ∀ x ∈ μ.support, BF g J Ro (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) O j x := by
    intro j
    obtain ⟨μ, h1, h2, h3⟩ := bin_build_law2 S O (Xb g J Ro j)
      (CombX.BadG.Xb_distinct g J hJ Ro j) (hG j) dRes
    refine ⟨μ, h1, h2, fun x hx => ⟨(h3 x hx).1, (h3 x hx).2.2, ?_⟩⟩
    have hx1 : (x.2.2.1, x.2.2.2, x.2.1) ∈ ((PMF.uniformOfFintype (Equiv.Perm (Fin g.q.μ))).bind
        (fun π => nfLaw dRes (g.MB.run O g.fuBn (setIn (fun _ => Word.zero w) buildCmd)
          (loadArr (Xb g J Ro j ∘ ⇑π))))).support := by
      rw [h1, PMF.support_map]; exact ⟨x, hx, rfl⟩
    rw [PMF.mem_support_bind_iff] at hx1
    obtain ⟨π, -, hπ⟩ := hx1
    have hnf := bin_nf S O (Xb g J Ro j) (CombX.BadG.Xb_distinct g J hJ Ro j) (hG j) π
    have hrun := mem_nfLaw dRes _ hnf _ hπ
    have hν' : x.2.1 ∈ ν.support := by
      have h4 : (x.1, x.2.1) ∈ (μ.map (fun x => (x.1, x.2.1))).support := by
        rw [PMF.support_map]; exact ⟨x, hx, rfl⟩
      rw [h2, PMF.mem_support_bind_iff] at h4
      obtain ⟨l, -, h5⟩ := h4
      rw [PMF.support_map] at h5
      obtain ⟨tr, htr, e5⟩ := h5
      rw [← (Prod.mk.inj e5).2]; exact htr
    exact closed_load g.MB O g.fuBn _ (Xb g J Ro j ∘ ⇑π) g.q.st hst (x.2.2.1, x.2.2.2, x.2.1) hrun
      (hν _ hν')
  choose μ h1 h2 h3 using hex
  refine ⟨μ, fun j => ⟨h2 j, h3 j⟩, ?_⟩
  refine CombX.LoopPi.loopLaw_congr _ _ _ _ g.q.B [] fun h _ hh => ⟨?_, rfl⟩
  simp only [List.length_nil, Nat.zero_add] at hh
  rw [dif_pos hh, ← h1]
  refine congrArg (PMF.bind _) (funext fun σ => ?_)
  unfold KB; rw [dif_pos hh]; rfl
include hJ S hG in
theorem bins_law_lift2 (hν : ∀ tr ∈ ν.support, ∀ e ∈ tr, e.2 < g.q.st) (hst : 3 * g.q.μ ≤ g.q.st)
    (τ : List (Res w) → Res w → Trace) :
    ∃ μ : Fin g.q.B → PMF ((Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w),
      (∀ j, (μ j).map (fun x => (x.1, x.2.1)) =
          (PMF.uniformOfFintype (Λ × Equiv.Perm (Fin m))).bind (fun l => ν.map fun t => (l, t))) ∧
      loopLaw (fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind (KB g J O Ro h))
          τ g.q.B [] =
        (loopLaw (κL g μ) (fun h y => τ (h.map Prod.snd) y.2) g.q.B []).map
          (fun p => (p.1.map Prod.snd, p.2)) ∧
      ∀ p ∈ (loopLaw (κL g μ) (fun h y => τ (h.map Prod.snd) y.2) g.q.B []).support,
        ∃ hl : p.1.length = g.q.B, ∀ j : Fin g.q.B,
          BF g J Ro (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) O j
            ((p.1[j.val]'(by rw [hl]; exact j.2)).1, (p.1[j.val]'(by rw [hl]; exact j.2)).2.2.2,
              (p.1[j.val]'(by rw [hl]; exact j.2)).2.1, (p.1[j.val]'(by rw [hl]; exact j.2)).2.2.1) := by
  obtain ⟨μ, hμ, he⟩ := bins_law2 g J hJ Ro S O hG hν hst τ
  refine ⟨μ, fun j => (hμ j).1, ?_, ?_⟩
  · rw [he]; exact bins_lift g μ τ
  · exact lift_inv g μ (fun j y => BF g J Ro (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) O j
      (y.1, y.2.2.2, y.2.1, y.2.2.1)) (fun j x hx => (hμ j).2 x hx) _
end bins
end CombX.HybQ
end
section
set_option autoImplicit false
namespace CombX.HybPost
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall OblivRAMLib2.SecX SmallX CombX.Look CombX.LkJunk CombX.Junk2 CombX.ExtJunk CombX.ExtG CombX.PostJunk CombX.BuildG CombX.Real140 CombX.PostQ CombX.Close140 CombX.Close140X CombX.ExtHyb CombX.Loop CombX.BuildPh
open scoped ENNReal
variable {w : ℕ}
section gen
variable {St C : Type}
theorem lookups_spec {K n m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (I : St → Regs w K → Mem w → Prop) (κ : St → LHist w → PMF C)
    (τ : St → LHist w → C → Trace) (α : St → LHist w → C → Option (Word w))
    (υ : St → LHist w → C → St)
    (hstep : ∀ σ r mem h, I σ r mem → ∃ Fm : C → Regs w K × Mem w,
      (∀ c, I (υ σ h c) (Fm c).1 (Fm c).2 ∧
        combAnswer S₁ S₂ (a.next h) (answer (Fm c).1) = α σ h c) ∧
      M.run O fuel (setIn r (lookupCmdX S₁ S₂ (a.next h))) mem =
        (κ σ h).map fun c => some ((Fm c).1, (Fm c).2, τ σ h c)) :
    ∀ (T : ℕ) (σ : St) (r : Regs w K) (mem : Mem w) (h : LHist w), I σ r mem →
      ∃ Mf : List C → Regs w K × Mem w,
        (∀ x ∈ (lkSpec κ τ α υ T σ h).support, I x.1 (Mf x.2.2).1 (Mf x.2.2).2) ∧
        realLookupsX M fuel O a S₁ S₂ T r mem h =
          (lkSpec κ τ α υ T σ h).map fun x => some ((Mf x.2.2).1, (Mf x.2.2).2, x.2.1) := by
  intro T
  induction T with
  | zero =>
    intro σ r mem h hI
    refine ⟨fun _ => (r, mem), fun x hx => ?_, ?_⟩
    · simp only [lkSpec, PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx; exact hI
    · simp only [realLookupsX, lkSpec, PMF.pure_map]
  | succ T ih =>
    intro σ r mem h hI
    obtain ⟨Fm, hFm, hrun⟩ := hstep σ r mem h hI
    choose Mfc hMfc using fun c =>
      ih (υ σ h c) (Fm c).1 (Fm c).2 (h ++ [(α σ h c, τ σ h c)]) (hFm c).1
    refine ⟨fun cs => match cs with
      | [] => (r, mem)
      | c :: cs => Mfc c cs, fun x hx => ?_, ?_⟩
    · simp only [lkSpec, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hx
      obtain ⟨c, -, x', hx', rfl⟩ := hx
      exact (hMfc c).1 x' hx'
    · simp only [realLookupsX]
      rw [hrun, PMF.bind_map]
      simp only [lkSpec, PMF.map_bind, PMF.map_comp]
      refine congrArg _ (funext fun c => ?_)
      simp only [Function.comp_apply]
      rw [(hFm c).2, (hMfc c).2]
      rfl
end gen
section hyb
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nP jP m₁P fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [iF : Fintype Λ₁] [iN : Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC m₁C fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
def IH (p : LkP w) (RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop)
    (RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop)
    (RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop) (O : Oracle w)
    (ℓ : Fin p.B → Fin LB → Option (Fin nB)) (σ : StH (w := w) p nP nB nC) (r : Regs w 990)
    (mem : Mem w) : Prop :=
  pcv r = 0 ∧ cnt r = 0 ∧ LkInv p RepP RepB RepC O σ.1 ℓ σ.2.1 σ.2.2 mem
include h in
theorem lookup_stepH (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    {m₁ m₂ n : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (a : OblivHT.Adversary w n)
    (fuel : ℕ) (hf : fL fP fB fC ≤ fuel)
    (σ : StH (w := w) p nP nB nC) (r : Regs w 990) (mem : Mem w) (hh : LHist w)
    (hI : IH p RepP RepB RepC O ℓ σ r mem) :
    ∃ Fm : CH (w := w) p jP jB jC → Regs w 990 × Mem w,
      (∀ c, IH p RepP RepB RepC O ℓ (υH p S₁ S₂ a σ hh c) (Fm c).1 (Fm c).2 ∧
        combAnswer S₁ S₂ (a.next hh) (answer (Fm c).1) = αH p S₁ S₂ a σ hh c) ∧
      (gM P dn Cm Sm ctl0).run O fuel (setIn r (lookupCmdX S₁ S₂ (a.next hh))) mem =
        (κH p O HP HB HC S₁ S₂ a σ hh).map fun c =>
          some ((Fm c).1, (Fm c).2, τH p LTP LTB LTC σ hh c) := by
  obtain ⟨hr0, hc0, hRP, hRB, hRC⟩ := hI
  set s := setIn r (lookupCmdX S₁ S₂ (a.next hh)) with hs
  obtain ⟨hp0, hdn, hs1, hsK, hsC, hcs, -, -⟩ := start_state h.hw S₁ S₂ (a.next hh) r hr0
  obtain ⟨GP, GB, GC, F, hGP, hGB, hGC, hF, hrun⟩ := lookup_run (Cm := Cm) (Sm := Sm) O h SP SB SC
    hP0 hB0 s mem hp0 hdn hs1 σ.1 ℓ σ.2.1 σ.2.2 hRP hRB hRC hlay haP haB haC
    (fun a b c => by rw [hcs, hc0]; have := hb a b c; omega)
  have hsK' : s 1 = cmdK (a.next hh) := hsK
  have hsC' : s 2 = cmdC S₁ S₂ (a.next hh) := hsC
  rw [hsK', hsC'] at hGP hGB hGC hrun
  have hn : none ∉ ((gM P dn Cm Sm ctl0).run O (fL fP fB fC) s mem).support := by
    intro hn
    rw [fL, hrun] at hn
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hn
    obtain ⟨_, -, _, -, _, -, _, -, hn⟩ := hn
    cases hn
  refine ⟨fun c => (F c.1 c.2.1 c.2.2.1 c.2.2.2,
    merge p.bC p.SpC (merge (p.bB + c.2.1 * p.SpB) p.SpB
      (merge p.bP p.SpP mem (GP c.1).2) (GB c.1 c.2.1 c.2.2.1).2) (GC c.1 c.2.1 c.2.2.1 c.2.2.2).2),
    fun c => ⟨⟨(hF _ _ _ _).1, (hF _ _ _ _).2.1, ?_⟩, ?_⟩, ?_⟩
  · exact lkInv_after p O hC0 hlay ℓ σ.2.1 mem hRB _ _ _ c.2.1 _ _ _ _
      ⟨(hGP c.1).2.1, (hGP c.1).2.2⟩ ⟨(hGB c.1 c.2.1 c.2.2.1).2.1, (hGB c.1 c.2.1 c.2.2.1).2.2⟩
      ⟨(hGC c.1 c.2.1 c.2.2.1 c.2.2.2).2.1, (hGC c.1 c.2.1 c.2.2.1 c.2.2.2).2.2⟩
  · simp only
    rw [(hF _ _ _ _).2.2.2, (hGP _).1, (hGB _ _ _).1, (hGC _ _ _ _).1]
    rfl
  · rw [run_mono _ O _ s mem hn fuel hf, fL, hrun]
    unfold κH
    simp only [PMF.map_bind, PMF.pure_map]
    rfl
include h in
theorem lookups_hyb (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    {m₁ m₂ n : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (a : OblivHT.Adversary w n)
    (fuel : ℕ) (hf : fL fP fB fC ≤ fuel) (T : ℕ)
    (σ : StH (w := w) p nP nB nC) (r : Regs w 990) (mem : Mem w) (h0 : LHist w)
    (hI : IH p RepP RepB RepC O ℓ σ r mem) :
    ∃ Mf : List (CH (w := w) p jP jB jC) → Regs w 990 × Mem w,
      (∀ x ∈ (lkSpec (κH p O HP HB HC S₁ S₂ a) (τH p LTP LTB LTC) (αH p S₁ S₂ a) (υH p S₁ S₂ a)
          T σ h0).support, IH p RepP RepB RepC O ℓ x.1 (Mf x.2.2).1 (Mf x.2.2).2) ∧
      realLookupsX (gM P dn Cm Sm ctl0) fuel O a S₁ S₂ T r mem h0 =
        (lkSpec (κH p O HP HB HC S₁ S₂ a) (τH p LTP LTB LTC) (αH p S₁ S₂ a) (υH p S₁ S₂ a)
          T σ h0).map fun x => some ((Mf x.2.2).1, (Mf x.2.2).2, x.2.1) :=
  lookups_spec (gM P dn Cm Sm ctl0) fuel O a S₁ S₂ (IH p RepP RepB RepC O ℓ) _ _ _ _
    (fun σ' r' mem' hh hI' => lookup_stepH (Cm := Cm) (Sm := Sm) O h SP SB SC hP0 hB0 hC0 hlay haP
      haB haC hb ℓ S₁ S₂ a fuel hf σ' r' mem' hh hI') T σ r mem h0 hI
theorem ext_start (hw : 16 ≤ w) (r : Regs w 990) (hp0 : pcv r = 0) :
    pcv (setIn r extractCmd) = 0 ∧ dn (setIn r extractCmd) = false ∧
      (setIn r extractCmd) 0 = wd w 2 ∧ cnt (setIn r extractCmd) = cnt r := by
  set s := setIn r extractCmd
  have e3 : ∀ i : Fin (990 + 3), 3 ≤ i.val → s i = r i := fun i hi => by
    simp only [s, setIn]; rw [dif_neg (by omega)]
  have hp : pcv s = 0 := by unfold pcv; rw [e3 pcR (by simp [pcR])]; exact hp0
  have s2 : s 2 = Word.zero w := rfl
  have z4 : Word.zero w ≠ wd w 4 := by
    rw [← wd_zero']; exact wd_ne hw (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hp, by simp [dn, hp, s2, z4], rfl, ?_⟩
  unfold cnt; rw [e3 iHi (by simp [iHi]), e3 iLo (by simp [iLo])]
include h in
theorem gpost_hyb (e : EG w) (hc : ECtl e P ctl0) (he : EGOK e)
    (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (SPe : LkX e.g.MP e.fuPe jP HP RepP teP LTP)
    (SBe : CombX.SpecB2 e.g.MB e.fuBe jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SCe : LkX e.g.MC e.fuCe jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (hbP : p.bP = e.g.q.ovA) (hSP : p.SpP = e.g.SpP) (hbB : p.bB = e.g.q.binA)
    (hSB : p.SpB = e.g.q.st) (hpB : p.B = e.g.q.B) (hbC : p.bC = e.g.bC) (hSC : p.SpC = e.g.SpC)
    (htP : ∀ a ∈ teP, a.2 < e.g.SpP) (htB : ∀ a ∈ teB, a.2 < e.g.q.st)
    (htC : ∀ a ∈ teC, a.2 < e.g.SpC)
    (hcn : teP.length + e.g.q.B * teB.length + teC.length + K330 e < e.g.C)
    {n m₁ m₂ : ℕ} (a : OblivHT.Adversary w n) (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (hfE : 1 + F300 e ≤ fuel) (tpre : Trace)
    (y : Regs w 990 × Mem w × Trace) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (σ : StH (w := w) p nP nB nC) (hI : IH p RepP RepB RepC O ℓ σ y.1 y.2.1)
    (hQ : QP (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP RepB RepC O e n m₁ m₂ a T fuel y) :
    ∃ Mf : List (CH (w := w) p jP jB jC) → Regs w 990 × Mem w,
      (∀ x ∈ (lkSpec (κH p O HP HB HC (readArrAt (3 * n) m₁ y.2.1)
          (readArrAt (3 * n + 3 * m₁) m₂ y.2.1) a) (τH p LTP LTB LTC)
          (αH p (readArrAt (3 * n) m₁ y.2.1) (readArrAt (3 * n + 3 * m₁) m₂ y.2.1) a)
          (υH p (readArrAt (3 * n) m₁ y.2.1) (readArrAt (3 * n + 3 * m₁) m₂ y.2.1) a)
          T σ []).support,
        IH p RepP RepB RepC O ℓ x.1 (Mf x.2.2).1 (Mf x.2.2).2 ∧ ZX e (Mf x.2.2).2 ∧
        ∃ (rP : Regs w 960) (mP : Mem w) (gB : Fin e.g.q.B → Z → Regs w 960 × Mem w)
          (rC : Regs w 960) (mC : Mem w),
          readArr nP mP = x.1.1 ∧
          (∀ u, ∀ z ∈ (κE (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u)))).support,
            readArr nB (gB u z).2 = outArr (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u))
              (θ' (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u))) z)) ∧
          readArr nC mC = x.1.2.2 ∧
          (gM P dn Cm Sm ctl0).run O fuel (setIn (Mf x.2.2).1 extractCmd) (Mf x.2.2).2 =
            (((loopLaw (κX e.g.q.B κE teB
                (fun u => marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u))) gB)
                (τB e.qBE) e.g.q.B []).bind
              fun q => ((Λ330 e (ext (baseB (ext (setIn (Mf x.2.2).1 extractCmd) rP) q.1) rC)
                (cnB (cnt (setIn (Mf x.2.2).1 extractCmd) + teP.length) q.1 + teC.length)
                (merge e.g.bC e.g.SpC (memF e.qBE 0
                  (merge e.g.q.ovA e.g.SpP (Mf x.2.2).2 mP) q.1) mC)).map
                  (addT (relT e.g.bC teC))).map (addT q.2)).map
                (addT (relT e.g.q.ovA teP))).map some) ∧
      Gpost (m₁ := m₁) (m₂ := m₂) (gM P dn Cm Sm ctl0) fuel O a T tpre (some y) =
        (lkSpec (κH p O HP HB HC (readArrAt (3 * n) m₁ y.2.1)
          (readArrAt (3 * n + 3 * m₁) m₂ y.2.1) a) (τH p LTP LTB LTC)
          (αH p (readArrAt (3 * n) m₁ y.2.1) (readArrAt (3 * n + 3 * m₁) m₂ y.2.1) a)
          (υH p (readArrAt (3 * n) m₁ y.2.1) (readArrAt (3 * n + 3 * m₁) m₂ y.2.1) a)
          T σ []).bind fun x =>
          ((gM P dn Cm Sm ctl0).run O fuel (setIn (Mf x.2.2).1 extractCmd) (Mf x.2.2).2).map fun
            | none => none
            | some (_, mem3, te) => some (tpre ++ y.2.2, readArrAt (3 * n) m₁ y.2.1,
                readArrAt (3 * n + 3 * m₁) m₂ y.2.1, x.2.1, readArr n mem3, te) := by
  obtain ⟨Mf, hMf, hL⟩ := lookups_hyb (Cm := Cm) (Sm := Sm) O h SP SB SC hP0 hB0 hC0 hlay haP haB
    haC hb ℓ (readArrAt (3 * n) m₁ y.2.1) (readArrAt (3 * n + 3 * m₁) m₂ y.2.1) a fuel hfL T σ
    y.1 y.2.1 [] hI
  refine ⟨Mf, fun x hx => ?_, ?_⟩
  · have hIx := hMf x hx
    have hsx : some ((Mf x.2.2).1, (Mf x.2.2).2, x.2.1) ∈ (realLookupsX (gM P dn Cm Sm ctl0) fuel O
        a (readArrAt (3 * n) m₁ y.2.1) (readArrAt (3 * n + 3 * m₁) m₂ y.2.1) T y.1 y.2.1 []).support := by
      rw [hL, PMF.support_map]; exact ⟨x, hx, rfl⟩
    obtain ⟨hz, -⟩ := hQ.2 _ hsx
    refine ⟨hIx, hz, ?_⟩
    obtain ⟨hp0, hc0, hLk⟩ := hIx
    obtain ⟨h1, h2, h3⟩ := reps_of_lkInv O e p hbP hSP hbB hSB hpB hbC hSC x.1.1 ℓ x.1.2.1 x.1.2.2
      (Mf x.2.2).2 hLk
    obtain ⟨sp, sd, s0, scn⟩ := ext_start h.hw (Mf x.2.2).1 hp0
    obtain ⟨rP, mP, gB, rC, mC, e1, e2, e3, hrun⟩ := extract_hyb O e SPe SBe SCe x.1.1
      (fun u => ℓ (Fin.cast hpB.symm u)) (fun u => x.1.2.1 (Fin.cast hpB.symm u)) x.1.2.2
      (Mf x.2.2).2 h1 h2 h3 (Cm := Cm) (Sm := Sm) hc he htP htB htC _ sp sd s0 hz
      (by rw [scn, hc0]; omega)
    refine ⟨rP, mP, gB, rC, mC, e1, e2, e3, ?_⟩
    have hn : none ∉ ((gM P dn Cm Sm ctl0).run O (1 + F300 e) (setIn (Mf x.2.2).1 extractCmd)
        (Mf x.2.2).2).support := by
      rw [hrun, PMF.support_map]; rintro ⟨_, -, hc'⟩; cases hc'
    rw [run_mono _ O _ _ _ hn fuel hfE, hrun]
  · show postB m₁ m₂ (gM P dn Cm Sm ctl0) fuel O a T y.1 y.2.1 (tpre ++ y.2.2) = _
    unfold postB
    simp only
    rw [hL, PMF.bind_map]
    refine congrArg _ (funext fun x => ?_)
    simp only [Function.comp_apply]
    exact congrArg _ (funext fun o => by rcases o with _ | ⟨_, _, _⟩ <;> rfl)
end hyb
end CombX.HybPost
end
section
set_option autoImplicit false
namespace CombX.OutM
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG CombX.ExtG SmallX.EmbedR960 PerfORAM
variable {w : ℕ}
theorem PO_ctlDep (o : OG w) : CtlDep (PO o) := by
  intro r r' h
  have hp : pcv r = pcv r' := by unfold pcv; rw [h pcR (by simp [pcR])]
  have hu : r uR = r' uR := h uR (by simp [uR])
  have hi : r RouteA.iR = r' RouteA.iR := h RouteA.iR (by simp [RouteA.iR])
  simp only [PO, lookP, selG, selE, hp, hu, hi]
theorem dn_pcv (r : Regs w 990) (h : dn r = true) : pcv r = 0 := by
  simp only [dn, decide_eq_true_eq] at h; exact h.1
theorem PO_pc0 (o : OG w) (r : Regs w 990) (h : pcv r = 0) : PO o r = none := by
  simp [PO, lookP, h]
theorem wd_ne' (hw : 16 ≤ w) {a b : ℕ} (ha : a < 65536) (hb : b < 65536) (h : a ≠ b) :
    wd w a ≠ wd w b := wd_ne hw ha hb h
theorem lkOK (o : OG w) (hk : OGOK o) : LkOK o.p (PO o) (ctlO o) where
  hw := hk.hw
  hBw := hk.hBw
  ctlDep := PO_ctlDep o
  pSel := fun r hr h12 => by
    unfold PO; rw [if_pos (by omega), if_neg (fun hh => hh.2 (h12 hh.1))]
  ctl := fun r hr => by
    have hdn : dn r = false := by
      rcases hr with h | h | h | h
      · exact dn_of_pcv r (by omega)
      · exact dn_of_pcv r (by omega)
      · exact dn_of_pcv r (by omega)
      · exact h.2.1
    unfold ctlO; rw [if_neg (by simp [hdn])]
    rcases hr with h | h | h | ⟨h0, -, h1⟩
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega)]
    · rw [if_pos h0, if_pos h1]
  halt := fun r hd => by unfold ctlO; rw [if_pos hd]
  clw := hk.hClw
theorem eCtl (o : OG w) (hk : OGOK o) : ECtl o.e (PO o) (ctlO o) where
  hw := hk.hw
  hP := PO_ctlDep o
  sel := fun s h1 h2 => by unfold PO; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  ctl := fun s h1 h2 _ => by
    unfold ctlO
    rw [if_neg (by simp [dn_of_pcv s (by omega : pcv s ≠ 0)]), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2⟩]
  halt := fun s hd => ⟨PO_pc0 o s (dn_pcv s hd), by unfold ctlO; rw [if_pos hd]⟩
  entry := fun s h0 hd hcmd => by
    refine ⟨PO_pc0 o s h0, ?_⟩
    have h1 : s 0 ≠ wd w 1 := by
      rw [hcmd]; exact wd_ne' hk.hw (by norm_num) (by norm_num) (by norm_num)
    have h2 : s 0 ≠ Word.zero w := by
      rw [hcmd, ← wd_zero']; exact wd_ne' hk.hw (by norm_num) (by norm_num) (by norm_num)
    unfold ctlO; rw [if_neg (by simp [hd]), if_pos h0, if_neg h1, if_neg h2, if_pos hcmd]
end CombX.OutM
end
section
set_option autoImplicit false
namespace CombX.RealCloseQ
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.LatGe CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
theorem gdL_len (g : BG w) {K : ℕ} (a : Lat g K) (h : GdL g a) : a.2.1.length = g.q.B :=
  CombX.Samp.seqL_len _ _ _ h.1
end CombX.RealCloseQ
end
section
set_option autoImplicit false
namespace CombX.HybS
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.LatGe CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
section le
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
open Classical in
theorem R140C_le_bind {γ : Type} (Good : Equiv.Perm (Fin g.q.n) → Prop)
    (Oπ : Equiv.Perm (Fin g.q.n) → Oracle w) (Q : Equiv.Perm (Fin g.q.n) → R3 w → Prop)
    (G : Equiv.Perm (Fin g.q.n) → Option (R3 w) → PMF γ) (r : Regs w 990) (cn : ℕ)
    (Sπ : Equiv.Perm (Fin g.q.n) → PMF γ)
    (h : ∀ π, Good π → ∀ z, ∑' y, LG140 g β hβ J t (Oπ π) r cn π (some y) *
      (if Q π y then G π (some y) z else 0) ≤ Sπ π z) (z : γ) :
    R140C g β hβ J t Good Oπ Q G r cn z ≤
      ((PMF.uniformOfFintype (Equiv.Perm (Fin g.q.n))).bind Sπ) z := by
  rw [PMF.bind_apply]
  unfold R140C
  refine ENNReal.tsum_le_tsum fun π => mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hπ : Good π
  · simp only [if_pos hπ]; exact h π hπ z
  · simp only [if_neg hπ, zero_mul, tsum_zero]; exact zero_le
end le
end CombX.HybS
end
section
set_option autoImplicit false
namespace CombX.ExtTail
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG SmallX.EmbedR960 PerfORAM CombX.ExtG
open OblivCircuit (Circuit readRecs)
open scoped ENNReal
variable {w : ℕ}
noncomputable def VA (e : EG w) (mem : Mem w) : Mem w :=
  view e.XA e.SpX (mAs e mem)
noncomputable def mOut (e : EG w) (mem : Mem w) (t : Circuit.Tape (ccRD w e.g.q.n)) : Mem w :=
  mCp e.srcO e.dstO e.NO 0 e.SpO (mRD e (mTE e (mAs e mem)) t)
theorem lam330_eq (e : EG w) (r : Regs w 990) (cn : ℕ) (mem : Mem w) :
    ∃ R : Regs w 990, Λ330 e r cn mem =
      (PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).map fun t => (R, mOut e mem t, TE e) := by
  unfold Λ330 Λ340 Λ350 Λ360 Λ370
  simp only [PMF.pure_map, PMF.map_bind]
  exact ⟨_, rfl⟩
noncomputable def Fo (e : EG w) (V : Mem w) (t : Circuit.Tape (ccRD w e.g.q.n)) :
    Fin e.g.q.n → Elem w :=
  fun i => decElem fun j => Circuit.run (ccRD w e.g.q.n) t (VT e V) (e.srcO (3 * i.val + j.val) - e.XA)
theorem view_merge_same (b Sp : ℕ) (mem mi : Mem w) :
    view b Sp (merge b Sp mem mi) = view 0 Sp mi := by
  funext a; simp only [view, merge]
  split_ifs with h1 h2 <;> first | rfl | (congr 1; omega)
theorem readArr_mOut (e : EG w) (he : EGOK e) (ho : EOGeo e) (mem : Mem w)
    (t : Circuit.Tape (ccRD w e.g.q.n)) :
    readArr e.g.q.n (mOut e mem t) = Fo e (VA e mem) t := by
  funext i
  unfold readArr Fo
  congr 1
  funext j
  have hi := i.2; have hj := j.2
  set a := 3 * i.val + j.val with ha
  have ha3 : a < 3 * e.g.q.n := by omega
  have haN : a < e.NO := by rw [ho.hNO]; exact ha3
  have hsd := he.hsdO a haN
  rw [ho.hdst a ha3] at hsd
  have hs := ho.hsrc a ha3
  unfold mOut mCp
  simp only [merge]
  rw [if_pos ⟨by omega, by omega⟩]
  have e1 : a - 0 = e.dstO a := by rw [ho.hdst a ha3]; omega
  rw [e1, CombX.CombSIn.cpOut_at _ _ _ _ he.hinjO a haN]
  simp only [view]
  rw [if_pos (he.hsdO a haN).1, Nat.zero_add]
  unfold mRD
  simp only [merge]
  rw [if_pos ⟨hs.1, hs.2⟩]
  congr 1
  unfold mTE VT VA
  rw [view_merge_same]
theorem fo_eq (e : EG w) (hs : ∀ a < 3 * e.g.q.n, e.srcO a = e.XA + a) (V : Mem w)
    (t : Circuit.Tape (ccRD w e.g.q.n)) :
    Fo e V t = readArr e.g.q.n (Circuit.run (ccRD w e.g.q.n) t (VT e V)) := by
  funext i
  unfold Fo readArr
  congr 1
  funext j
  have := i.2; have := j.2
  rw [hs _ (by omega), Nat.add_sub_cancel_left]
section binloop
open CombX.ExtHyb CombX.PiF
variable {LB : ℕ} {Z : Type}
theorem fmk {B : ℕ} {X : Type*} (f : Fin B → X) {a b : ℕ} (ha : a < B) (hb : b < B) (h : a = b) :
    f ⟨a, ha⟩ = f ⟨b, hb⟩ := by subst h; rfl
theorem loop_κX (B : ℕ) (κE : (Fin LB → Bool) → PMF Z) (te : Trace) (mk : Fin B → Fin LB → Bool)
    (gB : Fin B → Z → Regs w 960 × Mem w) (q : BLP w) :
    ∀ (k : ℕ) (h₀ : List (Res w)) (hk : h₀.length + k = B),
      loopLaw (κX B κE te mk gB) (τB q) k h₀ =
        (piF k fun i => κE (mk ⟨h₀.length + i.val, by omega⟩)).map fun z =>
          (h₀ ++ List.ofFn (fun i : Fin k => ((gB ⟨h₀.length + i.val, by omega⟩ (z i)).1,
              (gB ⟨h₀.length + i.val, by omega⟩ (z i)).2, te)),
            (List.ofFn fun i : Fin k => relT (q.bA + q.st * (h₀.length + i.val)) te).flatten) := by
  intro k
  induction k with
  | zero =>
    intro h₀ hk
    simp [loopLaw, piF_zero, PMF.pure_map]
  | succ k ih =>
    intro h₀ hk
    have hlt : h₀.length < B := by omega
    simp only [loopLaw]
    have e1 : κX B κE te mk gB h₀ = (κE (mk ⟨h₀.length, hlt⟩)).map fun z =>
        ((gB ⟨h₀.length, hlt⟩ z).1, (gB ⟨h₀.length, hlt⟩ z).2, te) := by
      unfold κX; rw [dif_pos hlt]
    rw [e1, PMF.bind_map, piF_succ, PMF.map_bind]
    have e0 : (⟨h₀.length + (0 : Fin (k + 1)).val, by omega⟩ : Fin B) = ⟨h₀.length, hlt⟩ :=
      Fin.ext (by simp)
    simp only [e0]
    refine congrArg (PMF.bind _) (funext fun z0 => ?_)
    simp only [Function.comp_apply]
    rw [ih (h₀ ++ [((gB ⟨h₀.length, hlt⟩ z0).1, (gB ⟨h₀.length, hlt⟩ z0).2, te)])
      (by simp; omega), PMF.map_comp, PMF.map_comp]
    have e2 : (piF k fun i : Fin k => κE (mk ⟨(h₀ ++ [((gB ⟨h₀.length, hlt⟩ z0).1,
        (gB ⟨h₀.length, hlt⟩ z0).2, te)]).length + i.val, by simp; omega⟩)) =
        piF k fun i : Fin k => κE (mk ⟨h₀.length + i.succ.val, by omega⟩) :=
      piF_congr _ _ _ fun i => by
        congr 2; apply Fin.ext; simp; omega
    rw [e2]
    refine congrArg (fun f => PMF.map f _) (funext fun z => ?_)
    simp only [Function.comp_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.flatten_cons,
      List.append_assoc, List.singleton_append, τB]
    refine Prod.ext ?_ ?_
    · simp only
      congr 2
      refine List.ofFn_inj.mpr (funext fun i => ?_)
      rw [fmk gB (a := (h₀ ++ [((gB ⟨h₀.length, hlt⟩ z0).1, (gB ⟨h₀.length, hlt⟩ z0).2, te)]).length +
        i.val) (b := h₀.length + i.succ.val) _ _ (by simp; omega)]
    · simp only [Fin.val_zero, Nat.add_zero]
      congr 1
      refine congrArg List.flatten (List.ofFn_inj.mpr (funext fun i => ?_))
      simp only [List.length_append, List.length_singleton, Fin.val_succ]
      rw [show h₀.length + 1 + i.val = h₀.length + (i.val + 1) by omega]
end binloop
section post
open CombX.HybPost CombX.ExtHyb CombX.PostQ CombX.LkJunk CombX.PostJunk SmallX OblivRAMLib2.SecX CombX.Junk2 CombX.ExtJunk CombX.Real140 CombX.Close140 CombX.Close140X
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nP jP fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [iF : Fintype Λ₁] [iN : Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
abbrev SubX (B : ℕ) (Z : Type) := Mem w × Mem w × (Fin B → Z → Regs w 960 × Mem w) × Mem w
noncomputable def M330 (e : EG w) (d : SubX (w := w) e.g.q.B Z) (hb : List (Res w)) : Mem w :=
  merge e.g.bC e.g.SpC (memF e.qBE 0 (merge e.g.q.ovA e.g.SpP d.1 d.2.1) hb) d.2.2.2
include h in
theorem gpost_closed (e : EG w) (hc : ECtl e P ctl0) (he : EGOK e) (ho : EOGeo e)
    (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (SPe : LkX e.g.MP e.fuPe jP HP RepP teP LTP)
    (SBe : CombX.SpecB2 e.g.MB e.fuBe jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SCe : LkX e.g.MC e.fuCe jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (hbP : p.bP = e.g.q.ovA) (hSP : p.SpP = e.g.SpP) (hbB : p.bB = e.g.q.binA)
    (hSB : p.SpB = e.g.q.st) (hpB : p.B = e.g.q.B) (hbC : p.bC = e.g.bC) (hSC : p.SpC = e.g.SpC)
    (htP : ∀ a ∈ teP, a.2 < e.g.SpP) (htB : ∀ a ∈ teB, a.2 < e.g.q.st)
    (htC : ∀ a ∈ teC, a.2 < e.g.SpC)
    (hcn : teP.length + e.g.q.B * teB.length + teC.length + K330 e < e.g.C)
    {m₁ m₂ : ℕ} (a : OblivHT.Adversary w e.g.q.n) (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (hfE : 1 + F300 e ≤ fuel) (tpre : Trace)
    (y : Regs w 990 × Mem w × Trace) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (σ : StH (w := w) p nP nB nC) (hI : IH p RepP RepB RepC O ℓ σ y.1 y.2.1)
    (hQ : QP (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP RepB RepC O e e.g.q.n m₁ m₂ a T
      fuel y) :
    ∃ d : StH (w := w) p nP nB nC × LHist w × List (CH (w := w) p jP jB jC) →
        SubX (w := w) e.g.q.B Z,
      (∀ x ∈ (lkSpec (κH p O HP HB HC (readArrAt (3 * e.g.q.n) m₁ y.2.1)
          (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a) (τH p LTP LTB LTC)
          (αH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          (υH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          T σ []).support,
        ZX e (d x).1 ∧ readArr nP (d x).2.1 = x.1.1 ∧
        (∀ u, ∀ z ∈ (κE (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u)))).support,
          readArr nB ((d x).2.2.1 u z).2 = outArr (ℓ (Fin.cast hpB.symm u))
            (x.1.2.1 (Fin.cast hpB.symm u))
            (θ' (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u))) z)) ∧
        readArr nC (d x).2.2.2 = x.1.2.2) ∧
      Gpost (m₁ := m₁) (m₂ := m₂) (gM P dn Cm Sm ctl0) fuel O a T tpre (some y) =
        (lkSpec (κH p O HP HB HC (readArrAt (3 * e.g.q.n) m₁ y.2.1)
          (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a) (τH p LTP LTB LTC)
          (αH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          (υH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          T σ []).bind fun x =>
          (loopLaw (κX e.g.q.B κE teB
              (fun u => marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u)))
              (d x).2.2.1) (τB e.qBE) e.g.q.B []).bind fun q =>
            (PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).map fun t =>
              some (tpre ++ y.2.2, readArrAt (3 * e.g.q.n) m₁ y.2.1,
                readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1, x.2.1,
                Fo e (VA e (M330 e (d x) q.1)) t,
                relT e.g.q.ovA teP ++ (q.2 ++ (relT e.g.bC teC ++ TE e))) := by
  classical
  obtain ⟨Mf, hMf, hG⟩ := gpost_hyb O h e hc he SP SB SC SPe SBe SCe hP0 hB0 hC0 hlay haP haB haC
    hb hbP hSP hbB hSB hpB hbC hSC htP htB htC hcn a T fuel hfL hfE tpre y ℓ σ hI hQ
  set L := lkSpec (κH p O HP HB HC (readArrAt (3 * e.g.q.n) m₁ y.2.1)
          (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a) (τH p LTP LTB LTC)
          (αH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          (υH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          T σ [] with hL
  obtain ⟨x0, hx0⟩ := L.support_nonempty
  have hex : ∀ x, ∃ dd : (Regs w 960 × Mem w × (Fin e.g.q.B → Z → Regs w 960 × Mem w) ×
      Regs w 960 × Mem w), x ∈ L.support → x0 ∈ L.support →
      readArr nP dd.2.1 = x.1.1 ∧
      (∀ u, ∀ z ∈ (κE (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u)))).support,
        readArr nB (dd.2.2.1 u z).2 = outArr (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u))
          (θ' (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u))) z)) ∧
      readArr nC dd.2.2.2.2 = x.1.2.2 ∧
      (gM P dn Cm Sm ctl0).run O fuel (setIn (Mf x.2.2).1 extractCmd) (Mf x.2.2).2 =
        (((loopLaw (κX e.g.q.B κE teB
            (fun u => marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u))) dd.2.2.1)
            (τB e.qBE) e.g.q.B []).bind
          fun q => ((Λ330 e (ext (baseB (ext (setIn (Mf x.2.2).1 extractCmd) dd.1) q.1) dd.2.2.2.1)
            (cnB (cnt (setIn (Mf x.2.2).1 extractCmd) + teP.length) q.1 + teC.length)
            (merge e.g.bC e.g.SpC (memF e.qBE 0
              (merge e.g.q.ovA e.g.SpP (Mf x.2.2).2 dd.2.1) q.1) dd.2.2.2.2)).map
              (addT (relT e.g.bC teC))).map (addT q.2)).map
            (addT (relT e.g.q.ovA teP))).map some := by
    intro x
    by_cases hx : x ∈ L.support
    · obtain ⟨-, -, rP, mP, gB, rC, mC, e1, e2, e3, e4⟩ := hMf x hx
      exact ⟨(rP, mP, gB, rC, mC), fun _ _ => ⟨e1, e2, e3, e4⟩⟩
    · obtain ⟨-, -, rP, mP, gB, rC, mC, -⟩ := hMf x0 hx0
      exact ⟨(rP, mP, gB, rC, mC), fun h' => absurd h' hx⟩
  choose dd hdd using hex
  refine ⟨fun x => ((Mf x.2.2).2, (dd x).2.1, (dd x).2.2.1, (dd x).2.2.2.2), fun x hx =>
    ⟨(hMf x hx).2.1, (hdd x hx hx0).1, (hdd x hx hx0).2.1, (hdd x hx hx0).2.2.1⟩, ?_⟩
  rw [hG]
  refine CombX.ExtHyb.bind_congr_supp _ _ _ fun x hx => ?_
  rw [(hdd x hx hx0).2.2.2]
  simp only [PMF.map_comp, PMF.map_bind]
  refine congrArg _ (funext fun q => ?_)
  obtain ⟨R, hR⟩ := lam330_eq e (ext (baseB (ext (setIn (Mf x.2.2).1 extractCmd) (dd x).1) q.1)
    (dd x).2.2.2.1) (cnB (cnt (setIn (Mf x.2.2).1 extractCmd) + teP.length) q.1 + teC.length)
    (merge e.g.bC e.g.SpC (memF e.qBE 0 (merge e.g.q.ovA e.g.SpP (Mf x.2.2).2 (dd x).2.1) q.1)
      (dd x).2.2.2.2)
  rw [hR, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun t => ?_)
  simp only [Function.comp_apply, addT]
  rw [readArr_mOut e he ho]
  rfl
def resL {B : ℕ} (gB : Fin B → Z → Regs w 960 × Mem w) (teB : Trace) (z : Fin B → Z) : List (Res w) :=
  List.ofFn fun u => ((gB u (z u)).1, (gB u (z u)).2, teB)
include h in
theorem gpost_explicit (e : EG w) (hc : ECtl e P ctl0) (he : EGOK e) (ho : EOGeo e)
    (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (SPe : LkX e.g.MP e.fuPe jP HP RepP teP LTP)
    (SBe : CombX.SpecB2 e.g.MB e.fuBe jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SCe : LkX e.g.MC e.fuCe jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (hbP : p.bP = e.g.q.ovA) (hSP : p.SpP = e.g.SpP) (hbB : p.bB = e.g.q.binA)
    (hSB : p.SpB = e.g.q.st) (hpB : p.B = e.g.q.B) (hbC : p.bC = e.g.bC) (hSC : p.SpC = e.g.SpC)
    (htP : ∀ a ∈ teP, a.2 < e.g.SpP) (htB : ∀ a ∈ teB, a.2 < e.g.q.st)
    (htC : ∀ a ∈ teC, a.2 < e.g.SpC)
    (hcn : teP.length + e.g.q.B * teB.length + teC.length + K330 e < e.g.C)
    {m₁ m₂ : ℕ} (a : OblivHT.Adversary w e.g.q.n) (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (hfE : 1 + F300 e ≤ fuel) (tpre : Trace)
    (y : Regs w 990 × Mem w × Trace) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (σ : StH (w := w) p nP nB nC) (hI : IH p RepP RepB RepC O ℓ σ y.1 y.2.1)
    (hQ : QP (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP RepB RepC O e e.g.q.n m₁ m₂ a T
      fuel y) :
    ∃ d : StH (w := w) p nP nB nC × LHist w × List (CH (w := w) p jP jB jC) →
        SubX (w := w) e.g.q.B Z,
      (∀ x ∈ (lkSpec (κH p O HP HB HC (readArrAt (3 * e.g.q.n) m₁ y.2.1)
          (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a) (τH p LTP LTB LTC)
          (αH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          (υH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          T σ []).support,
        ZX e (d x).1 ∧ readArr nP (d x).2.1 = x.1.1 ∧
        (∀ u, ∀ z ∈ (κE (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u)))).support,
          readArr nB ((d x).2.2.1 u z).2 = outArr (ℓ (Fin.cast hpB.symm u))
            (x.1.2.1 (Fin.cast hpB.symm u))
            (θ' (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u))) z)) ∧
        readArr nC (d x).2.2.2 = x.1.2.2) ∧
      Gpost (m₁ := m₁) (m₂ := m₂) (gM P dn Cm Sm ctl0) fuel O a T tpre (some y) =
        (lkSpec (κH p O HP HB HC (readArrAt (3 * e.g.q.n) m₁ y.2.1)
          (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a) (τH p LTP LTB LTC)
          (αH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          (υH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          T σ []).bind fun x =>
          (CombX.PiF.piF e.g.q.B fun u =>
              κE (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u)))).bind fun z =>
            (PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).map fun t =>
              some (tpre ++ y.2.2, readArrAt (3 * e.g.q.n) m₁ y.2.1,
                readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1, x.2.1,
                Fo e (VA e (M330 e (d x) (resL (d x).2.2.1 teB z))) t, TX e teP teB teC) := by
  obtain ⟨d, hd, hG⟩ := gpost_closed O h e hc he ho SP SB SC SPe SBe SCe hP0 hB0 hC0 hlay haP haB
    haC hb hbP hSP hbB hSB hpB hbC hSC htP htB htC hcn a T fuel hfL hfE tpre y ℓ σ hI hQ
  refine ⟨d, hd, ?_⟩
  rw [hG]
  refine congrArg (PMF.bind _) (funext fun x => ?_)
  rw [loop_κX e.g.q.B κE teB _ (d x).2.2.1 e.qBE e.g.q.B [] (by simp), PMF.bind_map]
  have e1 : (CombX.PiF.piF e.g.q.B fun i : Fin e.g.q.B =>
      κE (marks (ℓ (Fin.cast hpB.symm ⟨([] : List (Res w)).length + i.val, by simp⟩))
        (x.1.2.1 (Fin.cast hpB.symm ⟨([] : List (Res w)).length + i.val, by simp⟩)))) =
      CombX.PiF.piF e.g.q.B fun u =>
        κE (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u))) :=
    CombX.PiF.piF_congr _ _ _ fun i => by
      rw [show (⟨([] : List (Res w)).length + i.val, by simp⟩ : Fin e.g.q.B) = i from
        Fin.ext (by simp)]
  rw [e1]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  simp only [Function.comp_apply, List.nil_append]
  refine congrArg (fun f => PMF.map f _) (funext fun t => ?_)
  have e2 : (List.ofFn fun i : Fin e.g.q.B =>
      (((d x).2.2.1 ⟨([] : List (Res w)).length + i.val, by simp⟩ (z i)).1,
        ((d x).2.2.1 ⟨([] : List (Res w)).length + i.val, by simp⟩ (z i)).2, teB)) =
      resL (d x).2.2.1 teB z := by
    unfold resL
    refine List.ofFn_inj.mpr (funext fun i => ?_)
    rw [show (⟨([] : List (Res w)).length + i.val, by simp⟩ : Fin e.g.q.B) = i from Fin.ext (by simp)]
  have e3 : (List.ofFn fun i : Fin e.g.q.B =>
      relT (e.qBE.bA + e.qBE.st * (([] : List (Res w)).length + i.val)) teB).flatten =
      (List.ofFn fun u : Fin e.g.q.B => relT (e.g.q.binA + e.g.q.st * u.val) teB).flatten := by
    simp [EG.qBE]
  rw [e2, e3]
  rfl
end post
end CombX.ExtTail
end
section
set_option autoImplicit false
namespace CombX.ExtRec
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG SmallX.EmbedR960 PerfORAM CombX.ExtG CombX.ExtTail CombX.RDUnif
open OblivCircuit (Circuit readRecs Rec)
variable {w : ℕ}
def Canon3 (N : ℕ) (V : Mem w) : Prop :=
  ∀ j < N, ∀ c : Fin 3, V (3 * j + c.val) = encElem (decElem fun c' : Fin 3 => V (3 * j + c'.val)) c
theorem fo_law (e : EG w) (hs : ∀ a < 3 * e.g.q.n, e.srcO a = e.XA + a) (V : Mem w)
    (hz : ∀ a, 3 * e.g.q.n ≤ a → a < 3 * e.g.q.n + (cRD w e.g.q.n).cost → VT e V a = Word.zero w) :
    (PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).map (Fo e V) =
      (PMF.uniformOfFintype (cRD w e.g.q.n).Tape).map fun u i =>
        decElem (OptShuffle.output (cRD w e.g.q.n) u (yR e V) i) := by
  have e1 : Fo e V = (readArr e.g.q.n) ∘ fun t => (ccRD w e.g.q.n).run t (VT e V) := by
    funext t; rw [fo_eq e hs]; rfl
  rw [e1, ← PMF.map_comp]
  unfold ccRD
  rw [place_law (cRD w e.g.q.n) 3 e.g.q.n (by norm_num) _ hz, PMF.map_comp]
  refine congrArg (fun f => PMF.map f (PMF.uniformOfFintype (cRD w e.g.q.n).Tape))
    (funext fun u => funext fun i => ?_)
  simp only [Function.comp_apply, readArr]
  congr 1
  funext c
  have h := writeRecs_apply_in (VT e V) 0
    (OptShuffle.output (cRD w e.g.q.n) u (readRecs w 3 e.g.q.n 0 (VT e V))) i c
  simp only [Nat.zero_add] at h
  exact h
theorem canon_dum (hw : 1 ≤ w) (r : Rec w 3)
    (hr : ∀ c, r c = encElem (decElem r) c) (hm : mkC (OptCompact.header (by norm_num) r) = false)
    (c : Fin 3) : r c = Word.zero w := by
  have hd : decElem r = none := by
    unfold decElem; rw [if_neg]
    intro h; simp [mkC, OptCompact.header, h] at hm
  rw [hr c, hd]; rfl
noncomputable def nReal {N : ℕ} (x : Fin N → Rec w 3) : ℕ :=
  (Finset.univ.filter fun j => mks x j = true).card
theorem vt_zero (e : EG w) (he : EGOK e) (hw : 1 ≤ w) (hn : e.g.q.n ≤ e.NT) (V : Mem w)
    (hc : Canon3 e.NT V) (hr : nReal (xA e V) ≤ e.g.q.n)
    (hz : ∀ a, 3 * e.NT ≤ a → a < 3 * e.g.q.n + (cRD w e.g.q.n).cost → V a = Word.zero w) :
    ∀ a, 3 * e.g.q.n ≤ a → a < 3 * e.g.q.n + (cRD w e.g.q.n).cost → VT e V a = Word.zero w := by
  classical
  intro a h1 h2
  have hSp := he.hSpR
  unfold VT
  simp only [view]
  rw [if_pos (by omega), Nat.zero_add]
  by_cases ha : a < 3 * e.NT
  · obtain ⟨j, c, rfl⟩ := region_cases (s := 3) (n := e.NT) 0 a ⟨Nat.zero_le _, by omega⟩
    have h := writeRecs_apply_in V 0
      (readRecs w 3 e.NT 0 V ∘ σTC w e.NT (mks (readRecs w 3 e.NT 0 V))) j c
    rw [h]
    have hj : e.g.q.n ≤ j.val := by have := c.2; omega
    set σ := σTC w e.NT (mks (readRecs w 3 e.NT 0 V)) with hσ
    have hTC := (tc_out e.NT he.hNT (readRecs w 3 e.NT 0 V) (Classical.arbitrary _)).2.2
    have hum : mkC (OptCompact.header (by norm_num) ((readRecs w 3 e.NT 0 V ∘ σ) j)) = false := by
      by_contra hm
      rw [Bool.not_eq_false] at hm
      have hall : ∀ i : Fin e.NT, i ≤ j → mks (readRecs w 3 e.NT 0 V) (σ i) = true :=
        fun i hi => hTC i j hi hm
      have hsub : (Finset.univ.filter fun i : Fin e.NT => i ≤ j).map σ.toEmbedding ⊆
          Finset.univ.filter fun i => mks (readRecs w 3 e.NT 0 V) i = true := by
        intro x hx
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.toEmbedding_apply] at hx ⊢
        obtain ⟨i, hi, rfl⟩ := hx
        exact hall i hi
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_map] at hcard
      have : (Finset.univ.filter fun i : Fin e.NT => i ≤ j).card = j.val + 1 := by
        rw [show (Finset.univ.filter fun i : Fin e.NT => i ≤ j) = Finset.Iic j by
          ext; simp]
        simp
      unfold nReal xA at hr
      omega
    have hcanon : ∀ c', ((readRecs w 3 e.NT 0 V ∘ σ) j) c' =
        encElem (decElem ((readRecs w 3 e.NT 0 V ∘ σ) j)) c' := by
      intro c'
      have := hc (σ j).val (σ j).2 c'
      show V (0 + 3 * (σ j).val + c'.val) =
        encElem (decElem fun c'' : Fin 3 => V (0 + 3 * (σ j).val + c''.val)) c'
      simp only [Nat.zero_add]
      exact this
    exact canon_dum hw _ hcanon hum c
  · have := writeRecs_apply_out V 0
      (readRecs w 3 e.NT 0 V ∘ σTC w e.NT (mks (readRecs w 3 e.NT 0 V))) a (Or.inr (by omega))
    rw [this]
    exact hz a (by omega) h2
theorem VA_canon (e : EG w) (he : EGOK e) (hw : 1 ≤ w) (M : Mem w) : Canon3 e.NT (VA e M) := by
  intro j hj c
  have hbX := he.hbX; have hXS := he.hXS; have hT := he.hSpT
  have key : ∀ c' : Fin 3, VA e M (3 * j + c'.val) =
      encElem (decElem fun c'' : Fin 3 =>
        cpOut e.srcA e.dstA e.NA (view e.g.q.binA e.SpA M) (e.XA - e.g.q.binA + 3 * j + c''.val)) c' := by
    intro c'
    have := c'.2
    unfold VA mAs
    simp only [view, merge]
    rw [if_pos (by omega), if_pos ⟨by omega, by omega⟩]
    rw [show e.XA + (3 * j + c'.val) - e.g.q.binA = e.XA - e.g.q.binA + 3 * j + c'.val by omega]
    exact Canon.cnOut_rec _ _ _ j hj c'
  simp only [key, CombX.PileIn.decElem_encElem hw]
def Dsrc (e : EG w) (sR : Fin e.NT → ℕ) (M : Mem w) : Fin e.NT → Elem w :=
  fun j => decElem fun c => M (sR j + c.val)
theorem xA_VA (e : EG w) (he : EGOK e) (hw : 1 ≤ w) {sR : Fin e.NT → ℕ} (hg : EAGeo e sR)
    (M : Mem w) : xA e (VA e M) = fun j => encElem (Dsrc e sR M j) := by
  funext j c
  have hj := j.2
  have hc := VA_canon e he hw M j.val hj c
  show VA e M (0 + 3 * j.val + c.val) = _
  rw [Nat.zero_add, hc]
  suffices hd : (decElem fun c' : Fin 3 => VA e M (3 * j.val + c'.val)) = Dsrc e sR M j by
    rw [hd]
  have hbX := he.hbX; have hXS := he.hXS; have hT := he.hSpT
  have hrec : (fun c' : Fin 3 => VA e M (3 * j.val + c'.val)) = encElem (decElem fun c'' : Fin 3 =>
      cpOut e.srcA e.dstA e.NA (view e.g.q.binA e.SpA M) (e.XA - e.g.q.binA + 3 * j.val + c''.val)) := by
    funext c'
    have hc' := c'.2
    unfold VA mAs
    simp only [view, merge]
    rw [if_pos (by omega), if_pos ⟨by omega, by omega⟩]
    rw [show e.XA + (3 * j.val + c'.val) - e.g.q.binA = e.XA - e.g.q.binA + 3 * j.val + c'.val by omega]
    exact Canon.cnOut_rec _ _ _ j.val hj c'
  rw [hrec, CombX.PileIn.decElem_encElem hw]
  unfold Dsrc
  congr 1
  funext c''
  have hc'' := c''.2
  have ha : 3 * j.val + c''.val < e.NA := by rw [hg.hNA]; omega
  rw [show e.XA - e.g.q.binA + 3 * j.val + c''.val = e.dstA (3 * j.val + c''.val) by
    rw [hg.hdst _ (by omega)]; omega]
  rw [CombX.CombSIn.cpOut_at _ _ _ _ he.hinjA _ ha]
  simp only [view]
  rw [if_pos (he.hsdA _ ha).1, hg.hsrc j c'']
theorem mks_enc (hw : 1 ≤ w) {N : ℕ} (D : Fin N → Elem w) :
    mks (fun j => (encElem (D j) : Rec w 3)) = fun j => (D j).isSome := by
  funext j
  unfold mks mkC OptCompact.header
  cases hD : D j with
  | none =>
    simp only [hD, Option.isSome_none]
    show decide (Word.zero w = Word.ofNat w 1) = false
    simp only [decide_eq_false_iff_not]
    intro h
    have := congrArg Fin.val h
    simp only [Word.zero, Word.ofNat] at this
    have h2 : 1 % 2 ^ w = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    omega
  | some kv =>
    obtain ⟨k, v⟩ := kv
    simp only [hD, Option.isSome_some]
    show decide ((![Word.ofNat w 1, k, v] : Fin 3 → Word w) 0 = Word.ofNat w 1) = true
    simp
theorem fo_record (e : EG w) (he : EGOK e) (hw : 1 ≤ w) (hn : e.g.q.n ≤ e.NT)
    (hs : ∀ a < 3 * e.g.q.n, e.srcO a = e.XA + a) {sR : Fin e.NT → ℕ} (hg : EAGeo e sR)
    (M : Mem w) (hr : nReal (fun j => (encElem (Dsrc e sR M j) : Rec w 3)) ≤ e.g.q.n)
    (hz : ∀ a, 3 * e.NT ≤ a → a < 3 * e.g.q.n + (cRD w e.g.q.n).cost → VA e M a = Word.zero w) :
    (PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).map (Fo e (VA e M)) =
      (PMF.uniformOfFintype (cRD w e.g.q.n).Tape).map fun u i =>
        decElem (OptShuffle.output (cRD w e.g.q.n) u (yD e hn (Dsrc e sR M)) i) := by
  have hx := xA_VA e he hw hg M
  rw [fo_law e hs _ (vt_zero e he hw hn _ (VA_canon e he hw M) (by rw [hx]; exact hr) hz)]
  have hy : yR e (VA e M) = yD e hn (Dsrc e sR M) := by
    funext i
    rw [yR_eq e he hn]
    simp only [Function.comp_apply, hx, mks_enc hw, yD]
  rw [hy]
end CombX.ExtRec
end
section
set_option autoImplicit false
namespace CombX.ExtSrc
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.SetCall CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG SmallX.EmbedR960 PerfORAM CombX.ExtG CombX.ExtTail CombX.ExtRec
open OblivCircuit (Circuit readRecs Rec)
variable {w : ℕ}
section regions
variable {Z : Type} (e : EG w)
theorem resL_length {B : ℕ} (gB : Fin B → Z → Regs w 960 × Mem w) (teB : Trace) (z : Fin B → Z) :
    (resL gB teB z).length = B := by
  simp [resL]
theorem m330_C (d : SubX (w := w) e.g.q.B Z) (hb : List (Res w)) (a : ℕ) (ha : a < e.g.SpC) :
    M330 e d hb (e.g.bC + a) = d.2.2.2 a := by
  unfold M330 merge
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
theorem m330_B {nP nB nC : ℕ} (hG : SrcGeo e nP nB nC) (d : SubX (w := w) e.g.q.B Z) (teB : Trace)
    (z : Fin e.g.q.B → Z) (u : Fin e.g.q.B) (a : ℕ) (ha : a < e.g.q.st) :
    M330 e d (resL d.2.2.1 teB z) (e.g.q.binA + e.g.q.st * u.val + a) = (d.2.2.1 u (z u)).2 a := by
  have hu := u.2
  have hBC := hG.hBC
  have h1 : e.g.q.st * u.val + e.g.q.st ≤ e.g.q.B * e.g.q.st := by
    rw [← Nat.mul_succ, Nat.mul_comm e.g.q.B]; exact Nat.mul_le_mul_left _ hu
  unfold M330
  simp only [merge]
  rw [if_neg (by omega)]
  have hj : u.val < (resL d.2.2.1 teB z).length := by rw [resL_length]; exact hu
  have := CombX.CombSIn.memF_at e.qBE (merge e.g.q.ovA e.g.SpP d.1 d.2.1) (resL d.2.2.1 teB z) u.val hj a ha
  rw [show e.qBE.bA = e.g.q.binA from rfl, show e.qBE.st = e.g.q.st from rfl] at this
  rw [this]
  simp [resL]
theorem m330_P {nP nB nC : ℕ} (hG : SrcGeo e nP nB nC) (d : SubX (w := w) e.g.q.B Z)
    (hb : List (Res w)) (a : ℕ) (ha : a < e.g.SpP) (hh : hb.length ≤ e.g.q.B) :
    M330 e d hb (e.g.q.ovA + a) = d.2.1 a := by
  have hPB := hG.hPB
  have hm : e.g.q.st * hb.length ≤ e.g.q.B * e.g.q.st := by
    rw [Nat.mul_comm e.g.q.B]; exact Nat.mul_le_mul_left _ hh
  have hbC : e.g.bC = e.g.q.ovA + e.g.SpP := rfl
  unfold M330
  simp only [merge]
  rw [if_neg (by omega)]
  rw [CombX.CombBuild.memF_hi e.qBE _ hb 0 _ (by
    show e.g.q.binA + e.g.q.st * (0 + hb.length) ≤ e.g.q.ovA + a
    rw [Nat.zero_add]; omega)]
  unfold merge
  rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
theorem dsrc_M330 {nP nB nC : ℕ} (hG : SrcGeo e nP nB nC) (ι : Fin e.NT → SrcI nP e.g.q.B nB nC)
    (d : SubX (w := w) e.g.q.B Z) (teB : Trace) (z : Fin e.g.q.B → Z) :
    Dsrc e (sRof e ι) (M330 e d (resL d.2.2.1 teB z)) =
      Dcat (readArr nP d.2.1) (fun u => readArr nB (d.2.2.1 u (z u)).2) (readArr nC d.2.2.2) ι := by
  funext j
  have hP := hG.hP; have hB := hG.hB; have hC := hG.hC
  unfold Dsrc Dcat sRof
  rcases hι : ι j with i | ⟨u, i⟩ | i
  · simp only [readArr]
    congr 1; funext c
    have := i.2; have := c.2
    rw [Nat.add_assoc, m330_P e hG d _ _ (by omega) (le_of_eq (resL_length _ _ _))]
  · simp only [readArr]
    congr 1; funext c
    have := i.2; have := c.2
    rw [Nat.add_assoc, m330_B e hG d teB z u _ (by omega)]
  · simp only [readArr]
    congr 1; funext c
    have := i.2; have := c.2
    rw [Nat.add_assoc, m330_C e d _ _ (by omega)]
theorem va_zero (he : EGOK e) {nP nB nC : ℕ} (hG : SrcGeo e nP nB nC)
    (d : SubX (w := w) e.g.q.B Z) (hZ : ZX e d.1) (teB : Trace) (z : Fin e.g.q.B → Z) :
    ∀ a, 3 * e.NT ≤ a → a < 3 * e.g.q.n + (cRD w e.g.q.n).cost →
      VA e (M330 e d (resL d.2.2.1 teB z)) a = Word.zero w := by
  intro a h1 h2
  have hSp := he.hSpR; have hXA := he.hXA; have hbX := he.hbX
  have hPB := hG.hPB; have hBC := hG.hBC
  have hbC : e.g.bC = e.g.q.ovA + e.g.SpP := rfl
  unfold VA
  simp only [view]
  rw [if_pos (by omega)]
  rw [mAs_frame e he _ (e.XA + a) (fun i hi => by have := he.hdA i hi; omega) (by omega)]
  unfold M330
  simp only [merge]
  rw [if_neg (by omega)]
  rw [CombX.CombBuild.memF_hi e.qBE (e.XA + a) _ 0 _ (by
    rw [resL_length]; show e.g.q.binA + e.g.q.st * (0 + e.g.q.B) ≤ e.XA + a
    rw [Nat.zero_add, Nat.mul_comm]; omega)]
  unfold merge
  rw [if_neg (by omega)]
  exact hZ a h1 (by omega)
end regions
section post
open CombX.HybPost CombX.ExtHyb CombX.PostQ CombX.LkJunk CombX.PostJunk SmallX OblivRAMLib2.SecX CombX.Junk2 CombX.ExtJunk CombX.Real140 CombX.Close140 CombX.Close140X
variable {p : LkP w} {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (h : LkOK p P ctl0)
variable {nP jP fP : ℕ} {HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)}
  {RepP : Oracle w → (Fin nP → Elem w) → Regs w 960 → Mem w → Prop}
  {teP : Trace} {LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace}
  {nB jB m₁B LB fB : ℕ} {HB : Oracle w → Word w → Bins jB}
  {Λ₁ : Type} [iF : Fintype Λ₁] [iN : Nonempty Λ₁] {act : Equiv.Perm (Fin nB) → Equiv.Perm Λ₁}
  {lay : (Fin nB → Option (Bins jB)) → Λ₁ → Fin LB → Option (Fin nB)}
  {stp : (Fin nB → Option (Bins jB)) → Λ₁ → Fin m₁B → Option (Fin nB)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin LB → Bool) → PMF Z}
  {θ' : (Fin LB → Bool) → Z → Fin nB → Option (Fin LB)}
  {RepB : Oracle w → (Fin LB → Option (Fin nB)) → (Fin nB → Elem w) → Regs w 960 → Mem w → Prop}
  {GoodB : Oracle w → (Fin nB → Elem w) → Prop} {teB : Trace} {LTB : Bins jB → Trace}
  {nC jC fC : ℕ} {HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC)}
  {RepC : Oracle w → (Fin nC → Elem w) → Regs w 960 → Mem w → Prop}
  {teC : Trace} {LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace}
include h in
theorem gpost_record (e : EG w) (hc : ECtl e P ctl0) (he : EGOK e) (ho : EOGeo e)
    (SP : LkX p.MP fP jP HP RepP teP LTP)
    (SB : CombX.SpecB2 p.MB fB jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SC : LkX p.MC fC jC HC RepC teC LTC)
    (SPe : LkX e.g.MP e.fuPe jP HP RepP teP LTP)
    (SBe : CombX.SpecB2 e.g.MB e.fuBe jB m₁B LB HB Λ₁ act lay stp ν Z κE θ' RepB GoodB teB LTB)
    (SCe : LkX e.g.MC e.fuCe jC HC RepC teC LTC)
    (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, RepB O ℓ X r m → RepB O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hlay : p.bB + p.B * p.SpB ≤ p.bP ∧ p.bP + p.SpP ≤ p.bC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < p.SpB) (haC : ∀ c, ∀ e ∈ LTC c, e.2 < p.SpC)
    (hb : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ p.Cl)
    (hbP : p.bP = e.g.q.ovA) (hSP : p.SpP = e.g.SpP) (hbB : p.bB = e.g.q.binA)
    (hSB : p.SpB = e.g.q.st) (hpB : p.B = e.g.q.B) (hbC : p.bC = e.g.bC) (hSC : p.SpC = e.g.SpC)
    (htP : ∀ a ∈ teP, a.2 < e.g.SpP) (htB : ∀ a ∈ teB, a.2 < e.g.q.st)
    (htC : ∀ a ∈ teC, a.2 < e.g.SpC)
    (hcn : teP.length + e.g.q.B * teB.length + teC.length + K330 e < e.g.C)
    {m₁ m₂ : ℕ} (a : OblivHT.Adversary w e.g.q.n) (T fuel : ℕ) (hfL : fL fP fB fC ≤ fuel)
    (hfE : 1 + F300 e ≤ fuel) (tpre : Trace)
    (y : Regs w 990 × Mem w × Trace) (ℓ : Fin p.B → Fin LB → Option (Fin nB))
    (σ : StH (w := w) p nP nB nC) (hI : IH p RepP RepB RepC O ℓ σ y.1 y.2.1)
    (hQ : QP (P := P) (Cm := Cm) (Sm := Sm) (ctl0 := ctl0) p RepP RepB RepC O e e.g.q.n m₁ m₂ a T
      fuel y)
    (hw : 1 ≤ w) (hn : e.g.q.n ≤ e.NT) (hs : ∀ a < 3 * e.g.q.n, e.srcO a = e.XA + a)
    (hG : SrcGeo e nP nB nC) (ι : Fin e.NT → SrcI nP e.g.q.B nB nC) (hA : EAGeo e (sRof e ι))
    (hR : ∀ x ∈ (lkSpec (κH p O HP HB HC (readArrAt (3 * e.g.q.n) m₁ y.2.1)
          (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a) (τH p LTP LTB LTC)
          (αH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          (υH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
          T σ []).support,
        ∀ z ∈ (CombX.PiF.piF e.g.q.B fun u =>
          κE (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u)))).support,
        nReal (fun j => (encElem (DX (θ' := θ') e hpB ℓ ι x.1 z j) : Rec w 3)) ≤ e.g.q.n) :
    Gpost (m₁ := m₁) (m₂ := m₂) (gM P dn Cm Sm ctl0) fuel O a T tpre (some y) =
      (lkSpec (κH p O HP HB HC (readArrAt (3 * e.g.q.n) m₁ y.2.1)
        (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a) (τH p LTP LTB LTC)
        (αH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
        (υH p (readArrAt (3 * e.g.q.n) m₁ y.2.1) (readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1) a)
        T σ []).bind fun x =>
        (CombX.PiF.piF e.g.q.B fun u =>
            κE (marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u)))).bind fun z =>
          (PMF.uniformOfFintype (cRD w e.g.q.n).Tape).map fun u =>
            some (tpre ++ y.2.2, readArrAt (3 * e.g.q.n) m₁ y.2.1,
              readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1, x.2.1,
              (fun i => decElem (OptShuffle.output (cRD w e.g.q.n) u
                (yD e hn (DX (θ' := θ') e hpB ℓ ι x.1 z)) i)),
              TX e teP teB teC) := by
  obtain ⟨d, hd, hGp⟩ := gpost_explicit O h e hc he ho SP SB SC SPe SBe SCe hP0 hB0 hC0 hlay haP
    haB haC hb hbP hSP hbB hSB hpB hbC hSC htP htB htC hcn a T fuel hfL hfE tpre y ℓ σ hI hQ
  rw [hGp]
  refine CombX.ExtHyb.bind_congr_supp _ _ _ fun x hx => ?_
  refine CombX.ExtHyb.bind_congr_supp _ _ _ fun z hz => ?_
  obtain ⟨hZ, hdP, hdB, hdC⟩ := hd x hx
  have hzs := CombX.PiF.mem_support_piF _ _ z hz
  have hD : Dsrc e (sRof e ι) (M330 e (d x) (resL (d x).2.2.1 teB z)) =
      DX (θ' := θ') e hpB ℓ ι x.1 z := by
    rw [dsrc_M330 e hG ι (d x) teB z, hdP, hdC]
    unfold DX
    congr 1
    funext u
    exact hdB u (z u) (hzs u)
  have hFo := fo_record e he hw hn hs hA (M330 e (d x) (resL (d x).2.2.1 teB z))
    (by rw [hD]; exact hR x hx z hz) (va_zero e he hG (d x) hZ teB z)
  rw [hD] at hFo
  have e1 : (PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).map (fun t =>
      some (tpre ++ y.2.2, readArrAt (3 * e.g.q.n) m₁ y.2.1,
        readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1, x.2.1,
        Fo e (VA e (M330 e (d x) (resL (d x).2.2.1 teB z))) t, TX e teP teB teC)) =
      ((PMF.uniformOfFintype (Circuit.Tape (ccRD w e.g.q.n))).map
        (Fo e (VA e (M330 e (d x) (resL (d x).2.2.1 teB z))))).map (fun F =>
          some (tpre ++ y.2.2, readArrAt (3 * e.g.q.n) m₁ y.2.1,
            readArrAt (3 * e.g.q.n + 3 * m₁) m₂ y.2.1, x.2.1, F, TX e teP teB teC)) := by
    rw [PMF.map_comp]; rfl
  rw [e1, hFo, PMF.map_comp]
  rfl
end post
end CombX.ExtSrc
end
section
set_option autoImplicit false
namespace CombX.SpecW
open OblivRAM OblivHT OblivHT2 CombX.Loop
open scoped ENNReal
theorem tsum_bind_mul {α X : Type*} (μ : PMF α) (k : α → PMF X) (F : X → ℝ≥0∞) :
    ∑' x, (μ.bind k) x * F x = ∑' a, μ a * ∑' x, k a x * F x := by
  simp only [PMF.bind_apply]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  ring
theorem tsum_pure_mul {X : Type*} (x0 : X) (F : X → ℝ≥0∞) : ∑' x, (PMF.pure x0) x * F x = F x0 := by
  classical
  rw [tsum_eq_single x0 (fun x hx => by simp [PMF.pure_apply, hx])]
  simp
theorem tsum_map_mul {α X : Type*} (μ : PMF α) (f : α → X) (F : X → ℝ≥0∞) :
    ∑' x, (μ.map f) x * F x = ∑' a, μ a * F (f a) := by
  rw [PMF.map, tsum_bind_mul]
  refine tsum_congr fun a => ?_
  simp only [Function.comp_apply, tsum_pure_mul]
theorem tsum_opt' {X : Type*} (f : Option X → ℝ≥0∞) : ∑' o, f o = f none + ∑' y, f (some y) := by
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  symm
  rw [← (Option.some_injective X).tsum_eq]
  · simp
  · intro o ho
    cases o with
    | none => exact absurd (by simp) ho
    | some x => exact ⟨x, rfl⟩
noncomputable def oE {X : Type*} (H : X → ℝ≥0∞) : Option X → ℝ≥0∞
  | none => 0
  | some y => H y
theorem tsum_some_eq {X : Type*} (p : PMF (Option X)) (H : X → ℝ≥0∞) :
    ∑' y, p (some y) * H y = ∑' o, p o * oE H o := by
  rw [tsum_opt']; simp [oE]
theorem tsum_some_map {X Y : Type*} (p : PMF (Option X)) (f : X → Y) (H : Y → ℝ≥0∞) :
    ∑' y, (p.map (Option.map f)) (some y) * H y = ∑' x, p (some x) * H (f x) := by
  rw [tsum_some_eq, tsum_map_mul, tsum_some_eq]
  refine tsum_congr fun o => ?_
  cases o <;> rfl
theorem loop_proj {X Y : Type} (N : ℕ) (κ : List X → PMF X) (τ : List X → X → Trace) (φ : X → Y)
    (ρ : PMF Y) (hκ : ∀ h, h.length < N → (κ h).map φ = ρ) :
    ∀ k h, h.length + k ≤ N →
      (loopLaw κ τ k h).map (fun p => p.1.map φ) = (lpL ρ k).map (fun l => h.map φ ++ l) := by
  intro k
  induction k with
  | zero =>
    intro h _
    simp [loopLaw, lpL, PMF.pure_map]
  | succ k ih =>
    intro h hN
    simp only [loopLaw]
    rw [PMF.map_bind]
    have e1 : ∀ x : X, ((loopLaw κ τ k (h ++ [x])).map fun p => (p.1, τ h x ++ p.2)).map
        (fun p => p.1.map φ) = (lpL ρ k).map (fun l => h.map φ ++ φ x :: l) := by
      intro x
      rw [PMF.map_comp]
      have := ih (h ++ [x]) (by simp; omega)
      simp only [Function.comp_def]
      rw [this]
      congr 1; funext l; simp
    simp only [e1]
    have e2 : ((κ h).bind fun x => (lpL ρ k).map (fun l => h.map φ ++ φ x :: l)) =
        (((κ h).map φ).bind fun c => (lpL ρ k).map (fun l => h.map φ ++ c :: l)) := by
      rw [PMF.bind_map]; rfl
    rw [e2, hκ h (by omega)]
    simp only [lpL]
    rw [PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun c => ?_)
    rw [PMF.map_comp]
    rfl
theorem loop_tr {X : Type} (κ : List X → PMF X) (τ : List X → X → Trace) :
    ∀ k h, ∀ p ∈ (loopLaw κ τ k h).support, ∃ l : List X, l.length = k ∧ p = (h ++ l, trL τ h l) := by
  intro k
  induction k with
  | zero =>
    intro h p hp
    simp only [loopLaw, PMF.support_pure, Set.mem_singleton_iff] at hp
    exact ⟨[], rfl, by simp [hp, trL]⟩
  | succ k ih =>
    intro h p hp
    simp only [loopLaw, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hp
    obtain ⟨x, -, q, hq, rfl⟩ := hp
    obtain ⟨l, hl, rfl⟩ := ih (h ++ [x]) q hq
    exact ⟨x :: l, by simp [hl], by simp [trL]⟩
open OblivRAMLib2.SecXComb in
theorem injP_of {n m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n))
    (h1 : ∀ p q i, A p = some i → A q = some i → p = q)
    (h2 : ∀ i, i ∈ St ↔ ∃ p, A p = some i) : InjP St A :=
  ⟨h1, fun p i hp => (h2 i).mpr ⟨p, hp⟩, fun i hi => (h2 i).mp hi⟩
open OblivRAMLib2.SecXComb in
theorem absorb {n m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A)
    (hm : St.card ≤ m) :
    (PMF.uniformOfFintype (Equiv.Perm (Fin m))).map (fun σ : Equiv.Perm (Fin m) => A ∘ ⇑σ) =
      idealL m St := by
  obtain ⟨τ, hτ⟩ := trans_inj St A (canon m St) hA (injP_canon St hm)
  have e : (fun σ : Equiv.Perm (Fin m) => A ∘ ⇑σ) =
      (fun σ : Equiv.Perm (Fin m) => canon m St ∘ ⇑σ) ∘ (fun σ => τ⁻¹ * σ) := by
    funext σ q
    simp only [Function.comp_apply, Equiv.Perm.coe_mul]
    rw [← hτ]
    simp
  rw [e, ← PMF.map_comp]
  have := OblivRAMLib.uniform_map_equiv (Equiv.mulLeft τ⁻¹)
  rw [Equiv.coe_mulLeft] at this
  rw [this]
  rfl
theorem pmf_above {γ : Type} (z0 : γ) (L Sg Lb : γ → ℝ≥0∞) (h : ∀ z, L z ≤ Sg z + Lb z)
    (hm : ∑' z, Sg z + ∑' z, Lb z ≤ 1) :
    ∃ S : PMF γ, (∀ z, L z ≤ S z) ∧ (∀ z, Sg z ≤ S z) := by
  classical
  set M := ∑' z, Sg z + ∑' z, Lb z with hM
  let f : γ → ℝ≥0∞ := fun z => Sg z + Lb z + if z = z0 then 1 - M else 0
  have hf : HasSum f 1 := by
    rw [ENNReal.summable.hasSum_iff]
    show ∑' z, (Sg z + Lb z + if z = z0 then 1 - M else 0) = 1
    rw [ENNReal.tsum_add, ENNReal.tsum_add, tsum_ite_eq]
    exact add_tsub_cancel_of_le hm
  refine ⟨⟨f, hf⟩, fun z => le_trans (h z) ?_, fun z => ?_⟩
  · show Sg z + Lb z ≤ f z
    exact le_self_add
  · show Sg z ≤ f z
    exact le_trans le_self_add le_self_add
end CombX.SpecW
end
section
set_option autoImplicit false
namespace CombX.SpecPi
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.LatGe CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.LkB CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.Close140 CombX.Close140X CombX.HybQ SmallX.EmbedR960 CombX.Wrap CombX.ExpORP CombX.HybRep CombX.ExtG CombX.PostJunk CombX.PostQ CombX.LkJunk CombX.SpecW CombX.CopyORP CombX.StashPh
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
variable {w : ℕ}
theorem tsum_oE_map {X Y : Type*} (q : PMF (Option X)) (f : X → Y) (H : Y → ℝ≥0∞) :
    ∑' o, (q.map (Option.map f)) o * oE H o = ∑' o, q o * oE (H ∘ f) o := by
  rw [tsum_map_mul]
  refine tsum_congr fun o => ?_
  cases o <;> rfl
theorem tsum_oE_some {X : Type*} (μ : PMF X) (H : X → ℝ≥0∞) :
    ∑' o, (μ.map some) o * oE H o = ∑' y, μ y * H y := by
  rw [tsum_map_mul]; rfl
section decomp
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
open Classical in
theorem lhs_decomp (O : Oracle w) (r : Regs w 990) (cn : ℕ) (π : Equiv.Perm (Fin g.q.n))
    (H : R3 w → ℝ≥0∞) :
    ∑' y, LG140 g β hβ J t O r cn π (some y) * H y =
      ∑' x, (nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π)))) x *
        ∑' p, (loopLaw (fun h => (PMF.uniformOfFintype (Equiv.Perm (Fin g.qRD.μ))).bind
            (KB g J O (RoJ g β hβ π t) h)) (τB g.qBL) g.q.B []) p *
          (if G180 O g (cnB (cn + 2 * (ccTC w g.q.n).cost + KRD g + x.2.2.length) p.1)
              (memF g.qBL 0 (memL g β hβ J t (RoJ g β hβ π t) x.2.1 fun _ => 1) p.1) then
            ∑' y, (Λ180 O g (baseB (ext (rB g (r140 g r)) x.1) p.1)
                (cnB (cn + 2 * (ccTC w g.q.n).cost + KRD g + x.2.2.length) p.1)
                (memF g.qBL 0 (memL g β hβ J t (RoJ g β hβ π t) x.2.1 fun _ => 1) p.1)) y *
              H (addT (relT g.q.ovA (circTrace (ccTC w g.q.n)))
                (addT (tRD g) (addT (relT g.q.ovA x.2.2) (addT p.2 y))))
          else 0) := by
  unfold LG140
  rw [tsum_some_map, tsum_some_map]
  unfold L160G
  rw [tsum_some_eq, tsum_bind_mul]
  refine tsum_congr fun x => ?_
  congr 1
  rw [tsum_oE_map, tsum_bind_mul]
  refine tsum_congr fun p => ?_
  congr 1
  split_ifs
  · rw [tsum_oE_some, tsum_map_mul]
    rfl
  · rw [tsum_pure_mul]; rfl
end decomp
def φL {Λ : Type} {m : ℕ} (x : LRes w Λ m) : BCo Λ m := (x.1, x.2.2.2)
theorem trL_lift {Λ : Type} {m : ℕ} (q : BLP w) :
    ∀ (l h : List (LRes w Λ m)),
      trL (fun h y => τB q (h.map Prod.snd) y.2) h l = trB q.bA q.st (h.map φL) (l.map φL) := by
  intro l
  induction l with
  | nil => intro h; rfl
  | cons x l ih =>
    intro h
    simp only [trL, trB, List.map_cons] at ih ⊢
    rw [ih (h ++ [x])]
    simp [τB, φL, List.map_append]
section c180
variable {HC : Oracle w → Oracle w}
theorem lam180_law (O : Oracle w) (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B)
    (J : Fin g.q.n → Elem w) (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
    (Ro : Fin g.q.n → Role g.q.n g.q.B g.q.μ) (xP : Mem w)
    {jB mb : ℕ} {Λ : Type} {HBO : Oracle w}
    {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin mb → Option (Fin g.q.μ)}
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (cL : Fin g.q.B → Λ) (sL : Fin g.q.B → Equiv.Perm (Fin mb))
    (h : List (Res w)) (hl : h.length = g.q.B)
    (hS : ∀ (j : Fin g.q.B) (i : Fin mb) (c : Fin 3),
      (h[j.val]'(by rw [hl]; exact j.2)).2.1 (3 * g.q.μ + 3 * i.val + c.val) =
        encElem (stS g J Ro (stp := stp) HBO (cL j) (sL j) j i) c)
    {cOff : ℕ} (hC : CGeo g mb cOff)
    {jC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * mb) → Elem w) → Regs w 960 → Mem w → Prop}
    {StC : (Fin (g.q.B * mb) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * mb))}
    {tb te : Trace} {LT : OblivHTSpec.Bins jC → Trace}
    (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC g.m sC RepC StC tb te LT)
    (hG : OblivHTSpec.GoodC jC sC (HC O) (combI (fun j => stS g J Ro (stp := stp) HBO (cL j) (sL j) j)))
    (htb : ∀ e ∈ tb, e.2 < g.SpC) (r : Regs w 990) (cn : ℕ) :
    ∃ μC : PMF (Regs w 960 × Mem w),
      (∀ xc ∈ μC.support,
        RepC O (OblivHTSpec.dropS (StC (OblivHTSpec.hvec (OblivHTSpec.hsh jC (HC O))
          (combI (fun j => stS g J Ro (stp := stp) HBO (cL j) (sL j) j))))
          (combI (fun j => stS g J Ro (stp := stp) HBO (cL j) (sL j) j))) xc.1 xc.2 ∧
        view 0 g.SpC xc.2 = xc.2 ∧
        ∃ A : Fin g.m → Option (Fin (g.q.B * mb)), (∀ p q i, A p = some i → A q = some i → p = q) ∧
          (∀ i, i ∈ StC (OblivHTSpec.hvec (OblivHTSpec.hsh jC (HC O))
            (combI (fun j => stS g J Ro (stp := stp) HBO (cL j) (sL j) j))) ↔ ∃ p, A p = some i) ∧
          readArrAt (3 * (g.q.B * mb)) g.m xc.2 =
            placeArr (combI (fun j => stS g J Ro (stp := stp) HBO (cL j) (sL j) j)) A) ∧
      Λ180 O g r cn (memF g.qBL 0 (memL g β hβ J t Ro xP fun _ => 1) h) =
        μC.bind fun xc => (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))).bind fun π₁ =>
          (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))).bind fun π₂ =>
            PMF.pure (rF g (ext (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NI)) xc.1)
                (cn + 2 * (2 * g.NI) + tb.length),
              mH g β hβ J t Ro xP h xc.2 π₁ π₂,
              relT g.q.binA (circTrace (cpC (w := w) g.srcI g.dstI g.hI g.NI)) ++
                (relT g.bC tb ++ tF g)) := by
  set I := combI (fun j => stS g J Ro (stp := stp) HBO (cL j) (sL j) j) with hI
  have hS' := bins_hS g.qBL (memL g β hβ J t Ro xP fun _ => 1) g.q.μ mb hC.hst h hl
    (fun j => stS g J Ro (stp := stp) HBO (cL j) (sL j) j) hS
  have hD : DistinctKeys I :=
    combI_distinct g J hJ Ro (fun j => stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB HBO) (Xb g J Ro j))
      (cL j) ∘ ⇑(sL j)) (fun j p p' i h1 h2 => (sL j).injective (hstp _ _ _ _ i h1 h2))
  have hv := view180 g hC _ _ hS' (fun a ha => memLat_hi g hg β hβ J t ht Ro xP _ h hl a ha)
  obtain ⟨μ, h1, h2⟩ := cuckoo_build_law SC O I hD hG dRes
  obtain ⟨hnf, -⟩ := cuckoo_nf SC O I hD hG
  have e : nfLaw dRes (g.MC.run O g.fuC Wb (loadArr I)) = μ.map (fun x => (x.1, x.2, tb)) := h1
  refine ⟨μ, fun xc hxc => ⟨(h2 xc hxc).1, ?_, (h2 xc hxc).2⟩, ?_⟩
  · have hx' : (xc.1, xc.2, tb) ∈ (nfLaw dRes (g.MC.run O g.fuC Wb (loadArr I))).support := by
      rw [e, PMF.support_map]; exact ⟨xc, hxc, rfl⟩
    exact closed_load g.MC O g.fuC Wb I g.SpC hC.hSpC (xc.1, xc.2, tb)
      (mem_nfLaw dRes _ hnf _ hx') htb
  · unfold Λ180 Λ190 runC
    rw [hv, e, PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun xc => ?_)
    simp only [Function.comp_apply, lam200_eq, PMF.map_bind, PMF.pure_map]
    rfl
end c180
section specw
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP sP : ℕ}
  (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  (tbP tb : Trace) (ν : PMF Trace) {γ : Type}
open Classical in
noncomputable def Sg (sC : ℕ) (Ψ : PsiT g L m γ) (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (z : γ) :
    ℝ≥0∞ :=
  ∑' cs, (lpL (ρB (Λ := Λ) (m := m) ν) g.q.B) cs *
    (if OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π cs) then
      specC g β hβ J t StP lay stp StC tbP tb (HP := HP) (HB := HB) (HC := HC) Ψ O π cs z else 0)
end specw
theorem cLof_map {Λ : Type} [Nonempty Λ] {m : ℕ} (l : List (LRes w Λ m)) {B : ℕ} (hl : l.length = B)
    (j : Fin B) : cLof (l.map φL) j = (l[j.val]'(by rw [hl]; exact j.2)).1 := by
  unfold cLof
  rw [List.getD_eq_getElem _ _ (by simp [hl])]
  simp [φL]
open OblivRAMLib2.SecXComb in
theorem card_le_of_injP {n m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n))
    (hA : InjP St A) : St.card ≤ m := by
  classical
  rw [← card_some St A hA]
  exact le_trans (Fintype.card_subtype_le _) (by simp)
open OblivRAMLib2.SecXComb in
theorem tsum_absorb {n m : ℕ} (St : Finset (Fin n)) (A : Fin m → Option (Fin n)) (hA : InjP St A)
    (F : (Fin m → Option (Fin n)) → ℝ≥0∞) :
    ∑' σ, (PMF.uniformOfFintype (Equiv.Perm (Fin m))) σ * F (A ∘ ⇑σ) =
      ∑' A', (idealL m St) A' * F A' := by
  rw [← absorb St A hA (card_le_of_injP St A hA), tsum_map_mul]
theorem tsum_le_const {α : Type*} (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ a ∈ μ.support, f a ≤ c) : ∑' a, μ a * f a ≤ c := by
  calc ∑' a, μ a * f a ≤ ∑' a, μ a * c := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : a ∈ μ.support
        · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
        · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem addT_addT (a b : Trace) (y : R3 w) : addT a (addT b y) = addT (a ++ b) y := by
  simp [addT, List.append_assoc]
open Classical in
theorem kz_mass {X γ : Type} (μ : PMF X) (F : X → R3 w) (Q : R3 w → Prop) (G : Option (R3 w) → PMF γ) :
    ∑' z, ∑' y, μ y * (if Q (F y) then G (some (F y)) z else 0) ≤ 1 := by
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  refine tsum_le_const μ _ 1 fun y _ => ?_
  split_ifs
  · rw [PMF.tsum_coe]
  · simp
theorem tsum_le_supp {α : Type*} (μ : PMF α) (f f' : α → ℝ≥0∞) (h : ∀ a ∈ μ.support, f a ≤ f' a) :
    ∑' a, μ a * f a ≤ ∑' a, μ a * f' a :=
  ENNReal.tsum_le_tsum fun a => by
    by_cases ha : a ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (h a ha) zero_le
    · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
section good
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (hg : BGOK g) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w)
  (hJ : DistinctKeys J) (t : List ℕ) (ht : t.length = g.q.B)
  {jP sP : ℕ} {RepP : Oracle w → (Fin (g.q.n - g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK))}
  {jB m L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ)}
  {stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ)}
  {Rep : Oracle w → (Fin L → Option (Fin g.q.μ)) → (Fin g.q.μ → Elem w) → Regs w 960 → Mem w → Prop}
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo g m cOff) {pB cB : ℕ} (hE : EGeo g pB cB)
  {jC sC : ℕ} {RepC : Oracle w → (Fin (g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m))}
  {tbP tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec g.MC HC g.fuC jC g.m sC RepC StC tb teC LTC)
  (p : LkP w) (hbP : p.bP = g.q.ovA) (hSP : p.SpP = g.SpP) (hbB : p.bB = g.q.binA)
  (hSB : p.SpB = g.q.st) (hpB : p.B = g.q.B) (hbC : p.bC = g.bC) (hSC : p.SpC = g.SpC)
  {γ : Type} (O : Oracle w) (Q : R3 w → Prop) (G : Option (R3 w) → PMF γ) (Ψ : PsiT g L m γ)
open Classical in
include hg hJ ht hstp hCG hE SC hbP hSP hbB hSB hbC hSC in
theorem kz_good (hw : 16 ≤ w) (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hpB' : pB = g.q.ovA + 3 * (g.q.n - g.q.nK)) (hszP : 3 * (g.q.n - g.q.nK) + 3 * g.m ≤ g.SpP)
    (hcB : cB = g.bC + 3 * (g.q.B * m)) (hszC : 3 * (g.q.B * m) + 3 * g.m ≤ g.SpC)
    (htb : ∀ e ∈ tb, e.2 < g.SpC)
    (π : Equiv.Perm (Fin g.q.n))
    (hGΨ : ∀ (cs : List (BCo Λ m)) (y : R3 w), Q y →
      CombX.HybPost.IH p RepP Rep RepC O
        (fun u => LBof g β hβ J t lay (HB := HB) O π cs (Fin.cast hpB u))
        (XPof g β J t StP (HP := HP) O π, fun u => XBof g β hβ J t stp (HB := HB) O π cs (Fin.cast hpB u),
          XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) y.1 y.2.1 →
      G (some y) = Ψ y.2.2 (readArrAt (3 * g.q.n) g.m y.2.1)
        (readArrAt (3 * g.q.n + 3 * g.m) g.m y.2.1)
        (XPof g β J t StP (HP := HP) O π, XBof g β hβ J t stp (HB := HB) O π cs,
          XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)
        (LBof g β hβ J t lay (HB := HB) O π cs))
    (xP : Mem w)
    (hPR : RepP O (XPof g β J t StP (HP := HP) O π) (fun _ => Word.zero w) (view 0 g.SpP xP))
    (AP : Fin g.m → Option (Fin (g.q.n - g.q.nK)))
    (hAP : OblivRAMLib2.SecXComb.InjP (StPof g β J t StP (HP := HP) O π) AP)
    (hRA : readArrAt (3 * (g.q.n - g.q.nK)) g.m xP = placeArr (pIn g β J t π) AP)
    (l : List (LRes w Λ m)) (hl : l.length = g.q.B)
    (hBF : ∀ j : Fin g.q.B, BF g J (RoJ g β hβ π t) (HB := HB) (lay := lay) (stp := stp) (Rep := Rep) O j
      ((l[j.val]'(by rw [hl]; exact j.2)).1, (l[j.val]'(by rw [hl]; exact j.2)).2.2.2,
        (l[j.val]'(by rw [hl]; exact j.2)).2.1, (l[j.val]'(by rw [hl]; exact j.2)).2.2.1))
    (hGC : OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π (l.map φL)))
    (r : Regs w 990) (cn : ℕ) (T0 : Trace) (hT0 : T0 = relT g.q.ovA (circTrace (ccTC w g.q.n)) ++
      (tRD g ++ (relT g.q.ovA tbP ++ trL (fun h y => τB g.qBL (h.map Prod.snd) y.2) [] l))) (z : γ) :
    ∑' y, (Λ180 O g r cn (memF g.qBL 0 (memL g β hβ J t (RoJ g β hβ π t) xP fun _ => 1)
        (l.map Prod.snd))) y * (if Q (addT T0 y) then G (some (addT T0 y)) z else 0) ≤
      specC g β hβ J t StP lay stp StC tbP tb (HP := HP) (HB := HB) (HC := HC) Ψ O π (l.map φL) z := by
  set Ro := RoJ g β hβ π t with hRo
  set cs := l.map φL with hcs
  set h := l.map Prod.snd with hh
  have hlh : h.length = g.q.B := by rw [hh, List.length_map, hl]
  have hgj : ∀ j : Fin g.q.B, h[j.val]'(by rw [hlh]; exact j.2) = (l[j.val]'(by rw [hl]; exact j.2)).2 :=
    fun j => by simp [hh]
  have hc : ∀ j : Fin g.q.B, cLof cs j = (l[j.val]'(by rw [hl]; exact j.2)).1 := fun j => cLof_map l hl j
  have hS : ∀ (j : Fin g.q.B) (i : Fin m) (c : Fin 3),
      (h[j.val]'(by rw [hlh]; exact j.2)).2.1 (3 * g.q.μ + 3 * i.val + c.val) =
        encElem (stS g J Ro (stp := stp) (HB O) (cLof cs j).1 (cLof cs j).2 j i) c := by
    intro j i c
    rw [hgj j, hc j]
    exact (hBF j).2.1 i c
  obtain ⟨μC, hμC, hlaw⟩ := lam180_law O g hg β hβ J hJ t ht Ro xP hstp (fun j => (cLof cs j).1)
    (fun j => (cLof cs j).2) h hlh hS hCG SC hGC htb r cn
  rw [hlaw, tsum_bind_mul]
  refine tsum_le_const _ _ _ fun xc hxc => ?_
  obtain ⟨hRC, hclC, AC, hAC1, hAC2, hRAC⟩ := hμC xc hxc
  have hAC : OblivRAMLib2.SecXComb.InjP (StCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) AC :=
    injP_of _ AC hAC1 hAC2
  have hpt : ∀ π₁ π₂ : Equiv.Perm (Fin g.m),
      (if Q (addT T0 (rF g (ext (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NI)) xc.1)
            (cn + 2 * (2 * g.NI) + tb.length), mH g β hβ J t Ro xP h xc.2 π₁ π₂,
            relT g.q.binA (circTrace (cpC (w := w) g.srcI g.dstI g.hI g.NI)) ++ (relT g.bC tb ++ tF g)))
        then G (some (addT T0 (rF g (ext (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NI)) xc.1)
            (cn + 2 * (2 * g.NI) + tb.length), mH g β hβ J t Ro xP h xc.2 π₁ π₂,
            relT g.q.binA (circTrace (cpC (w := w) g.srcI g.dstI g.hI g.NI)) ++
              (relT g.bC tb ++ tF g)))) z else 0) ≤
      Ψ (trS g tbP tb cs) (placeArr (pIn g β J t π) (AP ∘ ⇑π₁))
        (placeArr (ICof g β hβ J t stp (HB := HB) O π cs) (AC ∘ ⇑π₂))
        (XPof g β J t StP (HP := HP) O π, XBof g β hβ J t stp (HB := HB) O π cs,
          XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)
        (LBof g β hβ J t lay (HB := HB) O π cs) z := by
    intro π₁ π₂
    split_ifs with hQ
    · rw [hGΨ cs _ hQ ?_]
      · have e1 : (addT T0 (rF g (ext (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NI)) xc.1)
            (cn + 2 * (2 * g.NI) + tb.length), mH g β hβ J t Ro xP h xc.2 π₁ π₂,
            relT g.q.binA (circTrace (cpC (w := w) g.srcI g.dstI g.hI g.NI)) ++
              (relT g.bC tb ++ tF g))).2.2 = trS g tbP tb cs := by
          simp only [addT, hT0, trS, List.append_assoc]
          rw [trL_lift g.qBL l []]
          rfl
        have e2 : readArrAt (3 * g.q.n) g.m (mH g β hβ J t Ro xP h xc.2 π₁ π₂) =
            placeArr (pIn g β J t π) (AP ∘ ⇑π₁) := by
          rw [mH_S1' g β hβ J t Ro hg hCG hE xP h hlh xc.2 π₁ π₂ _ hpB' hszP, hRA]
          rfl
        have e3 : readArrAt (3 * g.q.n + 3 * g.m) g.m (mH g β hβ J t Ro xP h xc.2 π₁ π₂) =
            placeArr (ICof g β hβ J t stp (HB := HB) O π cs) (AC ∘ ⇑π₂) := by
          rw [mH_S2' g β hβ J t Ro hg hE xP h xc.2 π₁ π₂ _ hcB hszC, hRAC]
          rfl
        rw [e1]
        show Ψ _ (readArrAt (3 * g.q.n) g.m (mH g β hβ J t Ro xP h xc.2 π₁ π₂))
          (readArrAt (3 * g.q.n + 3 * g.m) g.m (mH g β hβ J t Ro xP h xc.2 π₁ π₂)) _ _ z ≤ _
        rw [e2, e3]
      ·
        refine ⟨(rF_state hw g _ _).1, (rF_state hw g _ _).2, ?_⟩
        exact lkInv_hyb g β hβ J t Ro hg hCG hE xP h hlh xc.2 π₁ π₂ p hbP hSP hbB hSB hpB hbC hSC
          RepP Rep RepC O _ _ _ _ hPR
          (fun u => by
            have hb' := hBF (Fin.cast hpB u)
            have hcl := hb'.2.2
            have e1 : (h[u.val]'(by rw [hlh, ← hpB]; exact u.2)) =
                (l[(Fin.cast hpB u).val]'(by rw [hl]; exact (Fin.cast hpB u).2)).2 :=
              hgj (Fin.cast hpB u)
            rw [e1]
            simp only at hcl
            rw [hcl]
            unfold LBof XBof
            simp only
            rw [hc (Fin.cast hpB u)]
            exact hB0 _ _ _ _ hb'.1)
          (by rw [hclC]; exact hC0 _ _ _ hRC)
    · exact zero_le
  rw [tsum_bind_mul]
  calc ∑' π₁, (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))) π₁ *
        ∑' x, ((PMF.uniformOfFintype (Equiv.Perm (Fin g.m))).bind fun π₂ => PMF.pure
          (rF g (ext (ext r (setIdx (fun _ => Word.zero w : Regs w 960) g.NI)) xc.1)
            (cn + 2 * (2 * g.NI) + tb.length), mH g β hβ J t Ro xP h xc.2 π₁ π₂,
            relT g.q.binA (circTrace (cpC (w := w) g.srcI g.dstI g.hI g.NI)) ++
              (relT g.bC tb ++ tF g))) x * (if Q (addT T0 x) then G (some (addT T0 x)) z else 0)
      ≤ ∑' π₁, (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))) π₁ *
          ∑' π₂, (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))) π₂ *
            Ψ (trS g tbP tb cs) (placeArr (pIn g β J t π) (AP ∘ ⇑π₁))
              (placeArr (ICof g β hβ J t stp (HB := HB) O π cs) (AC ∘ ⇑π₂))
              (XPof g β J t StP (HP := HP) O π, XBof g β hβ J t stp (HB := HB) O π cs,
                XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)
              (LBof g β hβ J t lay (HB := HB) O π cs) z := by
        refine ENNReal.tsum_le_tsum fun π₁ => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [tsum_bind_mul]
        refine ENNReal.tsum_le_tsum fun π₂ => mul_le_mul_of_nonneg_left ?_ zero_le
        rw [tsum_pure_mul]
        exact hpt π₁ π₂
    _ = specC g β hβ J t StP lay stp StC tbP tb (HP := HP) (HB := HB) (HC := HC) Ψ O π cs z := by
        unfold specC
        rw [PMF.bind_apply]
        simp only [PMF.bind_apply]
        rw [tsum_absorb _ AP hAP (fun A1 => ∑' π₂, (PMF.uniformOfFintype (Equiv.Perm (Fin g.m))) π₂ *
          Ψ (trS g tbP tb cs) (placeArr (pIn g β J t π) A1)
            (placeArr (ICof g β hβ J t stp (HB := HB) O π cs) (AC ∘ ⇑π₂))
            (XPof g β J t StP (HP := HP) O π, XBof g β hβ J t stp (HB := HB) O π cs,
              XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)
            (LBof g β hβ J t lay (HB := HB) O π cs) z)]
        refine tsum_congr fun A1 => ?_
        congr 1
        rw [tsum_absorb _ AC hAC (fun A2 =>
          Ψ (trS g tbP tb cs) (placeArr (pIn g β J t π) A1)
            (placeArr (ICof g β hβ J t stp (HB := HB) O π cs) A2)
            (XPof g β J t StP (HP := HP) O π, XBof g β hβ J t stp (HB := HB) O π cs,
              XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)
            (LBof g β hβ J t lay (HB := HB) O π cs) z)]
open Classical in
include hg hJ ht hstp hCG hE SC hbP hSP hbB hSB hbC hSC in
theorem lhs_le_S {teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
    (SP : OblivHTSpec.CuckooSpec g.MP HP g.fuP jP g.m sP RepP StP tbP teP LTP)
    {s : ℕ} {act : Equiv.Perm (Fin g.q.μ) → Equiv.Perm Λ} {ν : PMF Trace} {Z : Type}
    {κE : (Fin L → Bool) → PMF Z} {θ' : (Fin L → Bool) → Z → Fin g.q.μ → Option (Fin L)}
    {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
    (S : OblivHTSpec.BinSpec g.MB HB g.fuBn jB m s L Λ act lay stp ν Z κE θ' Rep te LT)
    (hw : 16 ≤ w) (hP0 : ∀ X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hpB' : pB = g.q.ovA + 3 * (g.q.n - g.q.nK)) (hszP : 3 * (g.q.n - g.q.nK) + 3 * g.m ≤ g.SpP)
    (hcB : cB = g.bC + 3 * (g.q.B * m)) (hszC : 3 * (g.q.B * m) + 3 * g.m ≤ g.SpC)
    (htb : ∀ e ∈ tb, e.2 < g.SpC) (htbP : ∀ e ∈ tbP, e.2 < g.SpP)
    (hsP : 3 * (g.q.n - g.q.nK) ≤ g.SpP)
    (hν : ∀ tr ∈ ν.support, ∀ e ∈ tr, e.2 < g.q.st) (hst : 3 * g.q.μ ≤ g.q.st)
    (π : Equiv.Perm (Fin g.q.n))
    (hGΨ : ∀ (cs : List (BCo Λ m)) (y : R3 w), Q y →
      CombX.HybPost.IH p RepP Rep RepC O
        (fun u => LBof g β hβ J t lay (HB := HB) O π cs (Fin.cast hpB u))
        (XPof g β J t StP (HP := HP) O π, fun u => XBof g β hβ J t stp (HB := HB) O π cs (Fin.cast hpB u),
          XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) y.1 y.2.1 →
      G (some y) = Ψ y.2.2 (readArrAt (3 * g.q.n) g.m y.2.1)
        (readArrAt (3 * g.q.n + 3 * g.m) g.m y.2.1)
        (XPof g β J t StP (HP := HP) O π, XBof g β hβ J t stp (HB := HB) O π cs,
          XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)
        (LBof g β hβ J t lay (HB := HB) O π cs))
    (hP : OblivHTSpec.GoodC jP sP (HP O) (pIn g β J t π))
    (hB : ∀ j : Fin g.q.B, OblivHTSpec.GoodC jB s (HB O) (Xb g J (RoJ g β hβ π t) j))
    (r : Regs w 990) (cn : ℕ) (z0 : γ) :
    ∃ S' : PMF γ,
      (∀ z, ∑' y, LG140 g β hβ J t O r cn π (some y) * (if Q y then G (some y) z else 0) ≤ S' z) ∧
      (∀ z, Sg g β hβ J t StP lay stp StC tbP tb ν (HP := HP) (HB := HB) (HC := HC) sC Ψ O π z ≤
        S' z) := by
  classical
  set Ro := RoJ g β hβ π t with hRo
  obtain ⟨μP, hμP, hRP⟩ := cuckoo_build_law SP O (pIn g β J t π) (pIn_distinct g β J t π hJ) hP dRes
  obtain ⟨hPnf, -⟩ := cuckoo_nf SP O (pIn g β J t π) (pIn_distinct g β J t π hJ) hP
  have hμP' : nfLaw dRes (g.MP.run O g.fuP Wb (loadArr (pIn g β J t π))) =
      μP.map (fun x => (x.1, x.2, tbP)) := hμP
  obtain ⟨μ, hμm, he, hinv⟩ := bins_law_lift2 g J hJ Ro S O hB hν hst (τB g.qBL)
  set τ' : List (LRes w Λ m) → LRes w Λ m → Trace := fun h y => τB g.qBL (h.map Prod.snd) y.2
    with hτ'
  set lifted := loopLaw (κL g μ) τ' g.q.B [] with hlift
  have hmarg : lifted.map (fun q => q.1.map φL) = lpL (ρB (Λ := Λ) (m := m) ν) g.q.B := by
    have := loop_proj g.q.B (κL g μ) τ' φL (ρB ν) (fun h hh => by
      unfold κL; rw [dif_pos hh, PMF.map_comp]
      have e : (φL ∘ fun x : (Λ × Equiv.Perm (Fin m)) × Trace × Regs w 960 × Mem w =>
          ((x.1, resOf x) : LRes w Λ m)) = fun x => (x.1, x.2.1) := by
        funext x; rfl
      rw [e]; exact hμm ⟨h.length, hh⟩) g.q.B [] (by simp)
    rw [this]
    simp only [List.map_nil, List.nil_append]
    exact PMF.map_id _
  set T0 : List (LRes w Λ m) × Trace → Trace := fun q =>
    relT g.q.ovA (circTrace (ccTC w g.q.n)) ++ (tRD g ++ (relT g.q.ovA tbP ++ q.2)) with hT0
  set K : γ → Regs w 960 × Mem w → List (LRes w Λ m) × Trace → ℝ≥0∞ := fun z xa q =>
    if G180 O g (cnB (cn + 2 * (ccTC w g.q.n).cost + KRD g + tbP.length) (q.1.map Prod.snd))
        (memF g.qBL 0 (memL g β hβ J t Ro xa.2 fun _ => 1) (q.1.map Prod.snd)) then
      ∑' y, (Λ180 O g (baseB (ext (rB g (r140 g r)) xa.1) (q.1.map Prod.snd))
          (cnB (cn + 2 * (ccTC w g.q.n).cost + KRD g + tbP.length) (q.1.map Prod.snd))
          (memF g.qBL 0 (memL g β hβ J t Ro xa.2 fun _ => 1) (q.1.map Prod.snd))) y *
        (if Q (addT (T0 q) y) then G (some (addT (T0 q) y)) z else 0)
    else 0 with hK
  have hL : ∀ z, ∑' y, LG140 g β hβ J t O r cn π (some y) * (if Q y then G (some y) z else 0) =
      ∑' xa, μP xa * ∑' q, lifted q * K z xa q := by
    intro z
    rw [lhs_decomp, hμP', tsum_map_mul]
    refine tsum_congr fun xa => ?_
    congr 1
    rw [he, tsum_map_mul]
    refine tsum_congr fun q => ?_
    congr 1
    simp only [addT_addT, List.append_assoc]
    rfl
  have hgood : ∀ z, ∀ xa ∈ μP.support, ∀ q ∈ lifted.support,
      OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π (q.1.map φL)) →
      K z xa q ≤ specC g β hβ J t StP lay stp StC tbP tb (HP := HP) (HB := HB) (HC := HC) Ψ O π
        (q.1.map φL) z := by
    intro z xa hxa q hq hGC
    obtain ⟨hlq, hBF⟩ := hinv q hq
    obtain ⟨l', -, hq'⟩ := loop_tr (κL g μ) τ' g.q.B [] q hq
    have hq2 : q.2 = trL τ' [] q.1 := by rw [hq']; simp
    obtain ⟨hRP1, AP, hAP1, hAP2, hRA⟩ := hRP xa hxa
    have hclP : view 0 g.SpP xa.2 = xa.2 :=
      closed_load g.MP O g.fuP Wb (pIn g β J t π) g.SpP hsP (xa.1, xa.2, tbP)
        (mem_nfLaw dRes _ hPnf _ (by rw [hμP, PMF.support_map]; exact ⟨xa, hxa, rfl⟩)) htbP
    simp only [hK]
    split_ifs
    · exact kz_good g hg β hβ J hJ t ht hstp hCG hE SC p hbP hSP hbB hSB hpB hbC hSC O Q G Ψ hw
        hP0 hB0 hC0 hpB' hszP hcB hszC htb π hGΨ xa.2 (by rw [hclP]; exact hP0 _ _ _ hRP1) AP
        (injP_of _ AP hAP1 hAP2) hRA q.1 hlq hBF hGC _ _ (T0 q) (by simp only [hT0, hq2]; rfl) z
    · exact zero_le
  have hKm : ∀ xa q, ∑' z, K z xa q ≤ 1 := by
    intro xa q
    simp only [hK]
    split_ifs
    · exact kz_mass _ (addT (T0 q)) Q G
    · simp
  set Lb : γ → ℝ≥0∞ := fun z => ∑' xa, μP xa * ∑' q, lifted q *
    (if OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π (q.1.map φL)) then 0
      else K z xa q) with hLb
  have hSgq : ∀ z, Sg g β hβ J t StP lay stp StC tbP tb ν (HP := HP) (HB := HB) (HC := HC) sC Ψ O π z =
      ∑' q, lifted q * (if OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π
        (q.1.map φL)) then specC g β hβ J t StP lay stp StC tbP tb (HP := HP) (HB := HB) (HC := HC)
          Ψ O π (q.1.map φL) z else 0) := by
    intro z
    unfold Sg
    rw [← hmarg, tsum_map_mul]
  have hsplit : ∀ z, ∑' y, LG140 g β hβ J t O r cn π (some y) * (if Q y then G (some y) z else 0) ≤
      Sg g β hβ J t StP lay stp StC tbP tb ν (HP := HP) (HB := HB) (HC := HC) sC Ψ O π z + Lb z := by
    intro z
    rw [hL, hSgq]
    calc ∑' xa, μP xa * ∑' q, lifted q * K z xa q
        ≤ ∑' xa, μP xa * ∑' q, lifted q *
          ((if OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π (q.1.map φL)) then
              specC g β hβ J t StP lay stp StC tbP tb (HP := HP) (HB := HB) (HC := HC) Ψ O π
                (q.1.map φL) z else 0) +
            (if OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π (q.1.map φL)) then 0
              else K z xa q)) := by
          refine tsum_le_supp _ _ _ fun xa hxa => tsum_le_supp _ _ _ fun q hq => ?_
          split_ifs with hGC
          · rw [add_zero]; exact hgood z xa hxa q hq hGC
          · rw [zero_add]
      _ = ∑' xa, μP xa * ∑' q, lifted q *
            (if OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π (q.1.map φL)) then
              specC g β hβ J t StP lay stp StC tbP tb (HP := HP) (HB := HB) (HC := HC) Ψ O π
                (q.1.map φL) z else 0) + Lb z := by
          simp only [hLb, mul_add, ENNReal.tsum_add]
      _ = _ := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  have hmS : ∑' z, Sg g β hβ J t StP lay stp StC tbP tb ν (HP := HP) (HB := HB) (HC := HC) sC Ψ O π z =
      ∑' q, lifted q * (if OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π
        (q.1.map φL)) then 1 else 0) := by
    simp only [hSgq]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun q => ?_
    rw [ENNReal.tsum_mul_left]
    congr 1
    split_ifs
    · exact PMF.tsum_coe _
    · simp
  have hmL : ∑' z, Lb z ≤ ∑' q, lifted q * (if OblivHTSpec.GoodC jC sC (HC O)
      (ICof g β hβ J t stp (HB := HB) O π (q.1.map φL)) then 0 else 1) := by
    simp only [hLb]
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    refine tsum_le_const _ _ _ fun xa _ => ?_
    rw [ENNReal.tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun q => mul_le_mul_of_nonneg_left ?_ zero_le
    split_ifs
    · simp
    · exact hKm xa q
  have hm : ∑' z, Sg g β hβ J t StP lay stp StC tbP tb ν (HP := HP) (HB := HB) (HC := HC) sC Ψ O π z +
      ∑' z, Lb z ≤ 1 := by
    rw [hmS]
    calc _ ≤ ∑' q, lifted q * (if OblivHTSpec.GoodC jC sC (HC O)
          (ICof g β hβ J t stp (HB := HB) O π (q.1.map φL)) then 1 else 0) +
        ∑' q, lifted q * (if OblivHTSpec.GoodC jC sC (HC O)
          (ICof g β hβ J t stp (HB := HB) O π (q.1.map φL)) then 0 else 1) := add_le_add le_rfl hmL
      _ = 1 := by
        rw [← ENNReal.tsum_add]
        simp_rw [← mul_add]
        have e : ∀ q : List (LRes w Λ m) × Trace,
            ((if OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π (q.1.map φL))
              then (1 : ℝ≥0∞) else 0) + if OblivHTSpec.GoodC jC sC (HC O)
                (ICof g β hβ J t stp (HB := HB) O π (q.1.map φL)) then 0 else 1) = 1 := by
          intro q; split_ifs <;> simp
        simp_rw [e, mul_one]
        exact PMF.tsum_coe _
  exact pmf_above z0 _ _ Lb hsplit hm
end good
end CombX.SpecPi
end
section
set_option autoImplicit false
namespace CombX.SpecS
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.LatGe CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
section outer
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff) {pB cB : ℕ} (hE : EGeo o.e.g pB cB) (he : EGOK o.e)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
  {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ₁}
  {lay₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin o.e.g.q.μ)}
  {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
  {GoodB : Oracle w → (Fin o.e.g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  (SPl : LkX o.p.MP fP jP' HPf RepP teP' LTP')
  (SBl : CombX.SpecB2 o.p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCl : LkX o.p.MC fC jC' HCf RepC teC' LTC')
  (SPe : LkX o.e.g.MP o.e.fuPe jP' HPf RepP teP' LTP')
  (SBe : CombX.SpecB2 o.e.g.MB o.e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCe : LkX o.e.g.MC o.e.fuCe jC' HCf RepC teC' LTC')
def NR (O' : Oracle w) (adv : OblivHT.Adversary w o.e.g.q.n) (T : ℕ) (hpB : o.p.B = o.e.g.q.B)
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (S1 S2 : Fin o.e.g.m → Elem w)
    (σ : StH (w := w) o.p (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m))
    (ℓ : Fin o.p.B → Fin L → Option (Fin o.e.g.q.μ)) : Prop :=
  ∀ x ∈ (lkSpec (κH o.p O' HPf HBf HCf S1 S2 adv) (τH o.p LTP' LTB LTC') (αH o.p S1 S2 adv)
      (υH o.p S1 S2 adv) T σ []).support,
    ∀ z ∈ (CombX.PiF.piF o.e.g.q.B fun u =>
        κE₁ (SmallX.marks (ℓ (Fin.cast hpB.symm u)) (x.1.2.1 (Fin.cast hpB.symm u)))).support,
      nReal (fun j => (encElem (DX (θ' := θ₁) o.e hpB ℓ ι x.1 z j) : Rec w 3)) ≤ o.e.g.q.n
open Classical in
include hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe in
theorem real_specS (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    (adv : OblivHT.Adversary w o.e.g.q.n) (hJ : DistinctKeys adv.input) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
      x 1 ≠ wd w o.e.g.q.domD)
    (hμ : o.e.g.q.μ < 2 ^ w)
    (hP0 : ∀ O X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ O ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ O X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hpbP : o.p.bP = o.e.g.q.ovA) (hpSP : o.p.SpP = o.e.g.SpP) (hpbB : o.p.bB = o.e.g.q.binA)
    (hpSB : o.p.SpB = o.e.g.q.st) (hpB : o.p.B = o.e.g.q.B) (hpbC : o.p.bC = o.e.g.bC)
    (hpSC : o.p.SpC = o.e.g.SpC)
    (hlay : o.p.bB + o.p.B * o.p.SpB ≤ o.p.bP ∧ o.p.bP + o.p.SpP ≤ o.p.bC)
    (haP : ∀ a, ∀ e ∈ LTP' a, e.2 < o.p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < o.p.SpB) (haC : ∀ c, ∀ e ∈ LTC' c, e.2 < o.p.SpC)
    (hbL : ∀ a b c, (LTP' a).length + (LTB b).length + (LTC' c).length ≤ o.p.Cl)
    (hX : o.e.g.bC + o.e.g.SpC ≤ o.e.XA + 3 * o.e.NT)
    (htP : ∀ a ∈ teP', a.2 < o.e.g.SpP) (htB : ∀ a ∈ teB, a.2 < o.e.g.q.st)
    (htC : ∀ a ∈ teC', a.2 < o.e.g.SpC)
    (hcn : teP'.length + o.e.g.q.B * teB.length + teC'.length + K330 o.e < o.e.g.C)
    (hsP : 3 * (o.e.g.q.n - o.e.g.q.nK) ≤ o.e.g.SpP)
    (hbP3 : 3 * o.e.g.q.n ≤ o.p.bB) (hl : Lay o.e (3 * o.e.g.q.n))
    (hfL : fL fP fB fC ≤ fuel) (hfE : 1 + F300 o.e ≤ fuel)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < o.e.g.q.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < o.e.g.SpP) (htb : ∀ e ∈ tb, e.2 < o.e.g.SpC)
    (hb : c1 o.e.g + 2 * (ccTC w o.e.g.q.n).cost + KRD o.e.g + tbP.length + o.e.g.q.B * TB +
      2 * (2 * o.e.g.NI) + tb.length + K200 o.e.g < o.e.g.C)
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hmP : 16 * (o.e.g.q.n - o.e.g.q.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w) (hmB : 16 * o.e.g.q.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w) (hmC : 16 * (o.e.g.q.B * m) ≤ 2 ^ jC)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hqP : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τP bP)
    (hqB : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τB bB)
    (hqC : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τC bC)
    (Y : Lat o.e.g K → Oracle w → PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)))
    (hmPe : mP = o.e.g.m) (hmCe : mC = o.e.g.m)
    (hpB' : pB = o.e.g.q.ovA + 3 * (o.e.g.q.n - o.e.g.q.nK))
    (hszP : 3 * (o.e.g.q.n - o.e.g.q.nK) + 3 * o.e.g.m ≤ o.e.g.SpP)
    (hcB : cB = o.e.g.bC + 3 * (o.e.g.q.B * m)) (hszC : 3 * (o.e.g.q.B * m) + 3 * o.e.g.m ≤ o.e.g.SpC)
    (hst : 3 * o.e.g.q.μ ≤ o.e.g.q.st) (ho : EOGeo o.e) (hn : o.e.g.q.n ≤ o.e.NT)
    (hs : ∀ a < 3 * o.e.g.q.n, o.e.srcO a = o.e.XA + a)
    (hSG : SrcGeo o.e (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m))
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hA : EAGeo o.e (sRof o.e ι))
    (hR : ∀ (a : Lat o.e.g K) (O : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n)) (cs : List (BCo Λ m))
      (S1 S2 : Fin o.e.g.m → Elem w),
      NR o (θ₁ := θ₁) (κE₁ := κE₁) (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB)
        (LTC' := LTC') (Orun o adv hBK a O π) adv T hpB ι S1 S2
        (XPof o.e.g (βfun o.e.g a.1) adv.input a.2.1 StP (HP := fun O => O ∘ tagF τP bP)
          (Orun o adv hBK a O π) π,
         fun u => XBof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 stp
          (HB := fun O => O ∘ tagF τB bB) (Orun o adv hBK a O π) π cs (Fin.cast hpB u),
         XCof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 stp StC
          (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC) (Orun o adv hBK a O π) π cs)
        (fun u => LBof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 lay
          (HB := fun O => O ∘ tagF τB bB) (Orun o adv hBK a O π) π cs (Fin.cast hpB u))) :
    ∃ Sπ : Lat o.e.g K → Oracle w → Equiv.Perm (Fin o.e.g.q.n) →
        PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)),
      Close (realExpX o.e.g.m o.e.g.m (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel adv T)
        ((Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK).bind fun a =>
          (PMF.uniformOfFintype (Oracle w)).bind fun O =>
            if GdL o.e.g a then (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind (Sπ a O)
            else Y a O)
        (del140 o.e.g sP s sC m + uprob fun p : (Fin o.e.g.q.n → Fin o.e.g.q.B) ×
          (Fin o.e.g.q.nK → Fin o.e.g.q.B) => ¬ GLoad o.e.g.q.μ p.1 p.2) ∧
      ∀ a, GdL o.e.g a → ∀ O π, Good140 (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) o.e.g (βfun o.e.g a.1)
        (βfun_lt o.e.g a.1) adv.input a.2.1 (jP := jP) (sP := sP) (jB := jB) (s := s) (Orun o adv hBK a O π) π →
        ∀ z, Sg o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 StP lay stp StC tbP tb ν
          (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC) sC
          (PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) (Orun o adv hBK a O π) adv T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι) (Orun o adv hBK a O π) π z ≤ Sπ a O π z := by
  subst hmPe hmCe
  have hw := hk.hw
  have hex : ∀ (a : Lat o.e.g K) (O : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n)),
      ∃ S' : PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)), GdL o.e.g a → Good140 (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) o.e.g (βfun o.e.g a.1)
        (βfun_lt o.e.g a.1) adv.input a.2.1 (jP := jP) (sP := sP) (jB := jB) (s := s) (Orun o adv hBK a O π) π →
        (∀ z, ∑' y, LG140 o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1
            (Orun o adv hBK a O π) s0B (c1 o.e.g) π (some y) *
          (if QcR o RepP Rep RepC o.e.g.m o.e.g.m adv T fuel hBK a O
              (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π) y then
            Gpost (m₁ := o.e.g.m) (m₂ := o.e.g.m) (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel
              (Orun o adv hBK a O π) adv T (trAll o.e.g.q (βfun o.e.g a.1)) (some y) z else 0) ≤ S' z) ∧
        (∀ z, Sg o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 StP lay stp StC tbP tb ν
          (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC) sC
          (PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) (Orun o adv hBK a O π) adv T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι) (Orun o adv hBK a O π) π z ≤ S' z) := by
    intro a O π
    by_cases hc : GdL o.e.g a ∧ Good140 (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) o.e.g (βfun o.e.g a.1)
        (βfun_lt o.e.g a.1) adv.input a.2.1 (jP := jP) (sP := sP) (jB := jB) (s := s) (Orun o adv hBK a O π) π
    · obtain ⟨ha, hπ⟩ := hc
      obtain ⟨S', h1, h2⟩ := lhs_le_S o.e.g hg (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input hJ a.2.1
        (gdL_len o.e.g a ha) hstp hCG hE SC o.p hpbP hpSP hpbB hpSB hpB hpbC hpSC (Orun o adv hBK a O π)
        (QcR o RepP Rep RepC o.e.g.m o.e.g.m adv T fuel hBK a O
          (cvec o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) a.2.1 π))
        (Gpost (m₁ := o.e.g.m) (m₂ := o.e.g.m) (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel
          (Orun o adv hBK a O π) adv T (trAll o.e.g.q (βfun o.e.g a.1)))
        (PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
            (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁) (Orun o adv hBK a O π) adv T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
        SP S hw (hP0 _) (hB0 _) (hC0 _) hpB' hszP hcB hszC htb htbP hsP (fun tr h => (hν tr h).1) hst π
        (fun cs y hQ hI => gpost_record (Orun o adv hBK a O π) (lkOK o hk) o.e (eCtl o hk) he ho SPl SBl SCl
          SPe SBe SCe (hP0 _) (hB0 _) (hC0 _) hlay haP haB haC hbL hpbP hpSP hpbB hpSB hpB hpbC hpSC
          htP htB htC hcn adv T fuel hfL hfE _ y _ _ hI hQ (le_trans (by decide : 1 ≤ 16) hw) hn hs hSG ι hA
          (hR a O π cs _ _))
        hπ.1 hπ.2 s0B (c1 o.e.g) none
      exact ⟨S', fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨PMF.pure none, fun ha hπ => absurd ⟨ha, hπ⟩ hc⟩
  choose Sπ hSπ using hex
  refine ⟨Sπ, ?_, fun a ha O π hπ z => (hSπ a O π ha hπ).2 z⟩
  exact OptHT.comb_real_hyb o hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe fuel hfuel adv hJ T hBK
    hdom hdD hsub hμ hP0 hB0 hC0 hpbP hpSP hpbB hpSB hpB hpbC hpSC hlay haP haB haC hbL hX htP htB
    htC hcn hsP hbP3 hl hfL hfE TB hν htbP htb hb hjP hbP hmP hjB hbB hmB hjC hbC hmC hdisj hqP hqB
    hqC (fun a O => (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind (Sπ a O)) Y
    (fun a ha O z => by
      unfold RAQ RA
      exact R140C_le_bind o.e.g _ _ _ _ _ _ _ _ _ _ _ (fun π hπ z => (hSπ a O π ha hπ).1 z) z)
end outer
end CombX.SpecS
end
section
set_option autoImplicit false
namespace CombX.C6Count
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.PileIn CombX.SubIn CombX.PileLat CombX.CombSIn CombX.HybPost CombX.Look CombX.ExtRec CombX.ExtSrc CombX.SpecPi CombX.SpecS CombX.Compact CombX.Outer140 CombX.RoleMem CombX.BinsLat
open OblivCircuit (Rec)
variable {w : ℕ}
theorem sub_unvisited {n : ℕ} (X : Fin n → Elem w) (Q : List (Option (Word w))) :
    Sub (unvisited X Q) X := by
  classical
  intro i hi
  unfold unvisited at hi ⊢
  rcases hX : X i with _ | ⟨k, v⟩
  · simp only [hX] at hi; exact absurd rfl hi
  · simp only [hX] at hi ⊢
    split_ifs at hi ⊢ with hk
    · exact absurd rfl hi
    · rfl
theorem sub_ite {n : ℕ} (b : Bool) (X Y : Fin n → Elem w) (h : Sub Y X) :
    Sub (if b then X else Y) X := by
  cases b
  · exact h
  · exact Sub.refl X
theorem subH_υH {nP jP nB jB nC jC : ℕ} (p : LkP w) {m₁ m₂ n : ℕ} (S₁ : Fin m₁ → Elem w)
    (S₂ : Fin m₂ → Elem w) (a : OblivHT.Adversary w n) (σ : StH (w := w) p nP nB nC) (h : LHist w)
    (c : CH (w := w) p jP jB jC) : SubH (υH p S₁ S₂ a σ h c) σ := by
  classical
  refine ⟨sub_ite _ _ _ (sub_unvisited _ _), fun u => ?_, sub_ite _ _ _ (sub_unvisited _ _)⟩
  unfold υH
  simp only
  by_cases hu : u = c.2.1
  · subst hu
    rw [Function.update_self]
    exact sub_ite _ _ _ (sub_unvisited _ _)
  · rw [Function.update_of_ne hu]
    exact Sub.refl _
theorem lkSpec_rel {St C : Type} (R : St → St → Prop) (hrefl : ∀ σ, R σ σ)
    (htr : ∀ x y z, R x y → R y z → R x z) (κ : St → LHist w → PMF C)
    (τ : St → LHist w → C → Trace) (α : St → LHist w → C → Option (Word w))
    (υ : St → LHist w → C → St) (hυ : ∀ σ h c, R (υ σ h c) σ) :
    ∀ T σ h, ∀ x ∈ (lkSpec κ τ α υ T σ h).support, R x.1 σ := by
  intro T
  induction T with
  | zero =>
    intro σ h x hx
    simp only [lkSpec, PMF.support_pure, Set.mem_singleton_iff] at hx
    subst hx; exact hrefl σ
  | succ T ih =>
    intro σ h x hx
    simp only [lkSpec, PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hx
    obtain ⟨c, -, x', hx', rfl⟩ := hx
    exact htr _ _ _ (ih _ _ x' hx') (hυ σ h c)
theorem lkSpec_sub {nP jP nB jB nC jC : ℕ} (p : LkP w) (O : Oracle w)
    (HP : Oracle w → Word w → Fin (2 ^ jP) × Fin (2 ^ jP)) (HB : Oracle w → Word w → SmallX.Bins jB)
    (HC : Oracle w → Word w → Fin (2 ^ jC) × Fin (2 ^ jC))
    (LTP : Fin (2 ^ jP) × Fin (2 ^ jP) → Trace) (LTB : SmallX.Bins jB → Trace)
    (LTC : Fin (2 ^ jC) × Fin (2 ^ jC) → Trace)
    {m₁ m₂ n : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (a : OblivHT.Adversary w n)
    (T : ℕ) (σ : StH (w := w) p nP nB nC) (h : LHist w) :
    ∀ x ∈ (lkSpec (κH p O HP HB HC S₁ S₂ a) (τH p LTP LTB LTC) (αH p S₁ S₂ a) (υH p S₁ S₂ a) T σ
      h).support, SubH x.1 σ :=
  lkSpec_rel SubH SubH.refl (fun _ _ _ h1 h2 => h1.trans h2) _ _ _ _
    (fun σ h c => subH_υH p S₁ S₂ a σ h c) T σ h
theorem nReal_le_of_inj (hw : 1 ≤ w) {N n : ℕ} (D : Fin N → Elem w) (f : Fin N → Option (Fin n))
    (hf : ∀ j, D j ≠ none → f j ≠ none)
    (hinj : ∀ j j', D j ≠ none → D j' ≠ none → f j = f j' → j = j') :
    nReal (fun j => (encElem (D j) : Rec w 3)) ≤ n := by
  classical
  unfold nReal
  rw [mks_enc hw D]
  set S := Finset.univ.filter fun j => (D j).isSome = true with hS
  have hmem : ∀ j ∈ S, D j ≠ none := fun j hj => by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_ne_none] at hj
    exact hj
  have hcard : (S.image f).card = S.card :=
    Finset.card_image_of_injOn fun j hj j' hj' e => hinj j j' (hmem j hj) (hmem j' hj') e
  have hsub : S.image f ⊆ Finset.univ.map ⟨some, Option.some_injective _⟩ := by
    intro o ho
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (hf j (hmem j hj))
    rw [hi]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hcard] at this
  exact this
theorem rinv_spec {n : ℕ} {R : Type} (Ro : Fin n → R) (r : R) (i : Fin n) (h : rinv Ro r = some i) :
    Ro i = r := by
  unfold rinv at h
  split_ifs at h with hex
  · simp only [Option.some.injEq] at h
    rw [← h]; exact Classical.choose_spec hex
theorem dropS_ne {n : ℕ} {St : Finset (Fin n)} {I : Fin n → Elem w} {i : Fin n}
    (h : OblivHTSpec.dropS St I i ≠ none) : i ∉ St ∧ I i ≠ none := by
  unfold OblivHTSpec.dropS at h
  split_ifs at h with hi
  · exact absurd rfl h
  · exact ⟨hi, h⟩
section spec
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP : ℕ} (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) (cs : List (BCo Λ m))
noncomputable def posP (q : Fin (g.q.n - g.q.nK)) : Fin g.q.n :=
  σTC w g.q.n (mks (fun p => encElem (ovE g.q.μ (Lf t) β (J ∘ ⇑π) p)))
    ⟨q.val, lt_of_lt_of_le q.2 (Nat.sub_le _ _)⟩
def jOf (P : Fin (g.q.B * m)) : Fin g.q.B := ⟨P.val / m, div_lt_of_fin P⟩
def pOf (P : Fin (g.q.B * m)) : Fin m := ⟨P.val % m, Nat.mod_lt _ (pos_of_fin P)⟩
theorem P_ext {P P' : Fin (g.q.B * m)} (h1 : jOf g P = jOf g P') (h2 : pOf g P = pOf g P') :
    P = P' := by
  apply Fin.ext
  have a1 := congrArg Fin.val h1
  have a2 := congrArg Fin.val h2
  simp only [jOf, pOf] at a1 a2
  rw [← Nat.div_add_mod P.val m, ← Nat.div_add_mod P'.val m, a1, a2]
noncomputable def sOf (P : Fin (g.q.B * m)) : Option (Fin g.q.μ) :=
  stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) (jOf g P)))
    (cLof cs (jOf g P)).1 ((cLof cs (jOf g P)).2 (pOf g P))
noncomputable def fS (θ : Fin g.q.B → Fin g.q.μ → Option (Fin L)) :
    SrcI (g.q.n - g.q.nK) g.q.B g.q.μ (g.q.B * m) → Option (Fin g.q.n)
  | .inl q => some (π (posP g β J t π q))
  | .inr (.inl ur) => ((θ ur.1 ur.2).bind (LBof g β hβ J t lay (HB := HB) O π cs ur.1)).bind
      fun s => rinv (RoJ g β hβ π t) (Sum.inl (ur.1, s))
  | .inr (.inr P) => (sOf g β hβ J t stp (HB := HB) O π cs P).bind
      fun s => rinv (RoJ g β hβ π t) (Sum.inl (jOf g P, s))
def DS (XP : Fin (g.q.n - g.q.nK) → Elem w) (XB : Fin g.q.B → Fin g.q.μ → Elem w)
    (XC : Fin (g.q.B * m) → Elem w) (ℓ : Fin g.q.B → Fin L → Option (Fin g.q.μ))
    (θ : Fin g.q.B → Fin g.q.μ → Option (Fin L)) :
    SrcI (g.q.n - g.q.nK) g.q.B g.q.μ (g.q.B * m) → Elem w
  | .inl q => XP q
  | .inr (.inl ur) => SmallX.outArr (ℓ ur.1) (XB ur.1) (θ ur.1) ur.2
  | .inr (.inr P) => XC P
theorem pile_src (q : Fin (g.q.n - g.q.nK))
    (h : XPof g β J t StP (HP := HP) O π q ≠ none) :
    ∃ r, RoJ g β hβ π t (π (posP g β J t π q)) = Sum.inr r := by
  have h1 := (dropS_ne h).2
  have e : pIn g β J t π q = ovE g.q.μ (Lf t) β (J ∘ ⇑π) (posP g β J t π q) := rfl
  rw [e] at h1
  have hk : ¬ kp g.q.μ (Lf t) β (posP g β J t π q) := by
    intro hk; unfold ovE at h1; rw [if_pos hk] at h1; exact h1 rfl
  simp only [RoJ, Function.comp_apply, Equiv.symm_apply_apply]
  unfold rho
  rw [dif_neg hk]
  exact ⟨_, rfl⟩
theorem bin_src (u : Fin g.q.B) (s : Fin g.q.μ)
    (h : XBof g β hβ J t stp (HB := HB) O π cs u s ≠ none) :
    s ∉ OblivHTSpec.placedSet (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O))
      (Xb g J (RoJ g β hβ π t) u)) (cLof cs u).1) ∧
    ∃ i, rinv (RoJ g β hβ π t) (Sum.inl (u, s)) = some i := by
  obtain ⟨h1, h2⟩ := dropS_ne h
  refine ⟨h1, ?_⟩
  unfold Xb at h2
  rcases hr : rinv (RoJ g β hβ π t) (Sum.inl (u, s)) with _ | i
  · rw [hr] at h2; exact absurd rfl h2
  · exact ⟨i, rfl⟩
theorem comb_src (P : Fin (g.q.B * m))
    (h : XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs P ≠ none) :
    ∃ s, sOf g β hβ J t stp (HB := HB) O π cs P = some s ∧
      s ∈ OblivHTSpec.placedSet (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O))
        (Xb g J (RoJ g β hβ π t) (jOf g P))) (cLof cs (jOf g P)).1) ∧
      ∃ i, rinv (RoJ g β hβ π t) (Sum.inl (jOf g P, s)) = some i := by
  classical
  have h2 := (dropS_ne h).2
  unfold ICof combI stS placeArr at h2
  simp only [Function.comp_apply] at h2
  rcases hs : stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O)) (Xb g J (RoJ g β hβ π t) (jOf g P)))
      (cLof cs (jOf g P)).1 ((cLof cs (jOf g P)).2 (pOf g P)) with _ | s
  · exfalso
    have hs' := hs
    simp only [jOf, pOf] at hs'
    rw [hs'] at h2
    exact h2 rfl
  · have hs' := hs
    simp only [jOf, pOf] at hs'
    rw [hs'] at h2
    refine ⟨s, hs, ?_, ?_⟩
    · unfold OblivHTSpec.placedSet
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨_, hs⟩
    · unfold Xb at h2
      simp only [jOf] at h2 ⊢
      rcases hr : rinv (RoJ g β hβ π t) (Sum.inl (⟨P.val / m, div_lt_of_fin P⟩, s)) with _ | i
      · rw [hr] at h2; exact absurd rfl h2
      · exact ⟨i, rfl⟩
theorem fS_inj (XP : Fin (g.q.n - g.q.nK) → Elem w) (XB : Fin g.q.B → Fin g.q.μ → Elem w)
    (XC : Fin (g.q.B * m) → Elem w) (θ : Fin g.q.B → Fin g.q.μ → Option (Fin L))
    (hP : Sub XP (XPof g β J t StP (HP := HP) O π))
    (hB : ∀ u, Sub (XB u) (XBof g β hβ J t stp (HB := HB) O π cs u))
    (hC : Sub XC (XCof g β hβ J t stp StC (HB := HB) (HC := HC) O π cs))
    (hθ : ∀ u r r' x, θ u r = some x → θ u r' = some x → r = r')
    (hlay : ∀ hv l x x' i, lay hv l x = some i → lay hv l x' = some i → x = x')
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p') :
    (∀ y, DS g XP XB XC (LBof g β hβ J t lay (HB := HB) O π cs) θ y ≠ none →
      fS g β hβ J t lay stp (HB := HB) O π cs θ y ≠ none) ∧
    (∀ y y', DS g XP XB XC (LBof g β hβ J t lay (HB := HB) O π cs) θ y ≠ none →
      DS g XP XB XC (LBof g β hβ J t lay (HB := HB) O π cs) θ y' ≠ none →
      fS g β hβ J t lay stp (HB := HB) O π cs θ y = fS g β hβ J t lay stp (HB := HB) O π cs θ y' →
      y = y') := by
  have kP : ∀ q, XP q ≠ none → ∃ r, RoJ g β hβ π t (π (posP g β J t π q)) = Sum.inr r := fun q hq =>
    pile_src g β hβ J t StP (HP := HP) O π q (by rw [← hP q hq]; exact hq)
  have kB : ∀ u r, SmallX.outArr (LBof g β hβ J t lay (HB := HB) O π cs u) (XB u) (θ u) r ≠ none →
      ∃ x s i, θ u r = some x ∧ LBof g β hβ J t lay (HB := HB) O π cs u x = some s ∧
        s ∉ OblivHTSpec.placedSet (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O))
          (Xb g J (RoJ g β hβ π t) u)) (cLof cs u).1) ∧
        rinv (RoJ g β hβ π t) (Sum.inl (u, s)) = some i := by
    intro u r h
    unfold SmallX.outArr at h
    rcases hx : θ u r with _ | x
    · rw [hx] at h; exact absurd rfl h
    rw [hx] at h
    simp only [Option.bind_some] at h
    rcases hs : LBof g β hβ J t lay (HB := HB) O π cs u x with _ | s
    · rw [hs] at h; exact absurd rfl h
    rw [hs] at h
    simp only [Option.bind_some] at h
    obtain ⟨h1, i, hi⟩ := bin_src g β hβ J t stp (HB := HB) O π cs u s (by rw [← hB u s h]; exact h)
    exact ⟨x, s, i, rfl, hs, h1, hi⟩
  have kC : ∀ P, XC P ≠ none → ∃ s i, sOf g β hβ J t stp (HB := HB) O π cs P = some s ∧
      s ∈ OblivHTSpec.placedSet (stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB (HB O))
        (Xb g J (RoJ g β hβ π t) (jOf g P))) (cLof cs (jOf g P)).1) ∧
      rinv (RoJ g β hβ π t) (Sum.inl (jOf g P, s)) = some i := by
    intro P h
    obtain ⟨s, h1, h2, i, h3⟩ := comb_src g β hβ J t stp StC (HB := HB) (HC := HC) O π cs P
      (by rw [← hC P h]; exact h)
    exact ⟨s, i, h1, h2, h3⟩
  refine ⟨fun y hy => ?_, fun y y' hy hy' e => ?_⟩
  · rcases y with q | ⟨u, r⟩ | P
    · simp [fS]
    · obtain ⟨x, s, i, h1, h2, -, h3⟩ := kB u r hy
      simp only [fS, h1, h2, Option.bind_some, h3]
      simp
    · obtain ⟨s, i, h1, -, h2⟩ := kC P hy
      simp only [fS, h1, Option.bind_some, h2]
      simp
  ·
    rcases y with q | ⟨u, r⟩ | P <;> rcases y' with q' | ⟨u', r'⟩ | P'
    ·
      simp only [fS, Option.some.injEq] at e
      have e2 := π.injective e
      unfold posP at e2
      have e3 := (σTC w g.q.n _).injective e2
      have e4 : q = q' := Fin.ext (by simpa using congrArg Fin.val e3)
      rw [e4]
    · exfalso
      obtain ⟨rr, hrr⟩ := kP q hy
      obtain ⟨x, s, i, h1, h2, -, h3⟩ := kB u' r' hy'
      simp only [fS, h1, h2, Option.bind_some, h3, Option.some.injEq] at e
      have := rinv_spec _ _ _ h3
      rw [← e, hrr] at this
      exact Sum.inl_ne_inr this.symm
    · exfalso
      obtain ⟨rr, hrr⟩ := kP q hy
      obtain ⟨s, i, h1, -, h2⟩ := kC P' hy'
      simp only [fS, h1, Option.bind_some, h2, Option.some.injEq] at e
      have := rinv_spec _ _ _ h2
      rw [← e, hrr] at this
      exact Sum.inl_ne_inr this.symm
    · exfalso
      obtain ⟨rr, hrr⟩ := kP q' hy'
      obtain ⟨x, s, i, h1, h2, -, h3⟩ := kB u r hy
      simp only [fS, h1, h2, Option.bind_some, h3, Option.some.injEq] at e
      have := rinv_spec _ _ _ h3
      rw [e, hrr] at this
      exact Sum.inl_ne_inr this.symm
    ·
      obtain ⟨x, s, i, h1, h2, -, h3⟩ := kB u r hy
      obtain ⟨x', s', i', h1', h2', -, h3'⟩ := kB u' r' hy'
      simp only [fS, h1, h2, h1', h2', Option.bind_some, h3, h3', Option.some.injEq] at e
      subst e
      have r1 := rinv_spec _ _ _ h3
      have r2 := rinv_spec _ _ _ h3'
      rw [r1] at r2
      simp only [Sum.inl.injEq, Prod.mk.injEq] at r2
      obtain ⟨rfl, rfl⟩ := r2
      have hx : x = x' := hlay _ _ x x' s h2 h2'
      subst hx
      rw [hθ u r r' x h1 h1']
    · exfalso
      obtain ⟨x, s, i, h1, h2, hn, h3⟩ := kB u r hy
      obtain ⟨s', i', h1', hp, h2'⟩ := kC P' hy'
      simp only [fS, h1, h2, h1', Option.bind_some, h3, h2', Option.some.injEq] at e
      subst e
      have r1 := rinv_spec _ _ _ h3
      have r2 := rinv_spec _ _ _ h2'
      rw [r1] at r2
      simp only [Sum.inl.injEq, Prod.mk.injEq] at r2
      obtain ⟨hu, hs⟩ := r2
      subst hu hs
      exact hn hp
    · exfalso
      obtain ⟨rr, hrr⟩ := kP q' hy'
      obtain ⟨s, i, h1, -, h2⟩ := kC P hy
      simp only [fS, h1, Option.bind_some, h2, Option.some.injEq] at e
      have := rinv_spec _ _ _ h2
      rw [e, hrr] at this
      exact Sum.inl_ne_inr this.symm
    · exfalso
      obtain ⟨x', s', i', h1', h2', hn, h3'⟩ := kB u' r' hy'
      obtain ⟨s, i, h1, hp, h2⟩ := kC P hy
      simp only [fS, h1', h2', h1, Option.bind_some, h3', h2, Option.some.injEq] at e
      subst e
      have r1 := rinv_spec _ _ _ h3'
      have r2 := rinv_spec _ _ _ h2
      rw [r1] at r2
      simp only [Sum.inl.injEq, Prod.mk.injEq] at r2
      obtain ⟨hu, hs⟩ := r2
      subst hu hs
      exact hn hp
    ·
      obtain ⟨s, i, h1, -, h2⟩ := kC P hy
      obtain ⟨s', i', h1', -, h2'⟩ := kC P' hy'
      simp only [fS, h1, h1', Option.bind_some, h2, h2', Option.some.injEq] at e
      subst e
      have r1 := rinv_spec _ _ _ h2
      have r2 := rinv_spec _ _ _ h2'
      rw [r1] at r2
      simp only [Sum.inl.injEq, Prod.mk.injEq] at r2
      obtain ⟨hj, hs⟩ := r2
      subst hs
      unfold sOf at h1 h1'
      rw [← hj] at h1'
      have hp := (cLof cs (jOf g P)).2.injective (hstp _ _ _ _ s h1 h1')
      rw [P_ext g hj hp]
end spec
theorem cntM_le {L n : ℕ} (ℓ : Fin L → Option (Fin n)) (X : Fin n → Elem w)
    (hℓ : ∀ x x' i, ℓ x = some i → ℓ x' = some i → x = x') :
    SmallX.cntM (SmallX.marks ℓ X) ≤ n := by
  classical
  unfold SmallX.cntM
  set S := Finset.univ.filter fun x => SmallX.marks ℓ X x = true with hS
  have hmem : ∀ x ∈ S, ℓ x ≠ none := fun x hx => by
    have hx' : SmallX.marks ℓ X x = true := (Finset.mem_filter.mp hx).2
    unfold SmallX.marks at hx'
    intro h; rw [h] at hx'; simp at hx'
  have hcard : (S.image ℓ).card = S.card := Finset.card_image_of_injOn fun x hx x' hx' e => by
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (hmem x hx)
    exact hℓ x x' i hi (by rw [← e, hi])
  have hsub : S.image ℓ ⊆ Finset.univ.map ⟨some, Option.some_injective _⟩ := by
    intro o ho
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (hmem x hx)
    rw [hi]
    exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hcard] at this
  exact this
section nr
variable {HP HB HC : Oracle w → Oracle w} (o : CombX.OutM.OG w)
  (β : ℕ → ℕ) (hβ : ∀ p, β p < o.e.g.q.B) (J : Fin o.e.g.q.n → Elem w) (t : List ℕ)
  {jP : ℕ} (StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iN : Nonempty Λ]
  (lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ))
  (stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ))
  {jC : ℕ} (StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m)))
  {jP' jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace} {HBf : Oracle w → Word w → SmallX.Bins jB}
  {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)} {LTB : SmallX.Bins jB → Trace}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
theorem nr_spec (hw : 1 ≤ w) (hθ : CombX.ThetaOK2 κE₁ θ₁)
    (hlay : ∀ hv l x x' i, lay hv l x = some i → lay hv l x' = some i → x = x')
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hι : Function.Injective ι) (O O' : Oracle w) (adv : OblivHT.Adversary w o.e.g.q.n) (T : ℕ)
    (hpB : o.p.B = o.e.g.q.B) (π : Equiv.Perm (Fin o.e.g.q.n)) (cs : List (BCo Λ m))
    (S1 S2 : Fin o.e.g.m → Elem w) :
    NR o (θ₁ := θ₁) (κE₁ := κE₁) (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB)
      (LTC' := LTC') O' adv T hpB ι S1 S2
      (XPof o.e.g β J t StP (HP := HP) O π,
       fun u => XBof o.e.g β hβ J t stp (HB := HB) O π cs (Fin.cast hpB u),
       XCof o.e.g β hβ J t stp StC (HB := HB) (HC := HC) O π cs)
      (fun u => LBof o.e.g β hβ J t lay (HB := HB) O π cs (Fin.cast hpB u)) := by
  intro x hx z hz
  have hs := lkSpec_sub o.p O' HPf HBf HCf LTP' LTB LTC' S1 S2 adv T _ [] x hx
  set XB : Fin o.e.g.q.B → Fin o.e.g.q.μ → Elem w := fun u => x.1.2.1 (Fin.cast hpB.symm u) with hXB
  set θ : Fin o.e.g.q.B → Fin o.e.g.q.μ → Option (Fin L) := fun u =>
    θ₁ (SmallX.marks (LBof o.e.g β hβ J t lay (HB := HB) O π cs u) (XB u)) (z u) with hθd
  have hz' := CombX.PiF.mem_support_piF _ _ z hz
  have hθi : ∀ u r r' y, θ u r = some y → θ u r' = some y → r = r' := by
    intro u r r' y h1 h2
    exact (hθ _ (cntM_le _ _ (hlay _ _)) (z u) (hz' u)).1 r r' y h1 h2
  have eD : ∀ j, DX (θ' := θ₁) o.e hpB
      (fun u => LBof o.e.g β hβ J t lay (HB := HB) O π cs (Fin.cast hpB u)) ι x.1 z j =
      DS o.e.g x.1.1 XB x.1.2.2 (LBof o.e.g β hβ J t lay (HB := HB) O π cs) θ (ι j) := by
    intro j
    unfold DX Dcat DS
    rcases ι j with q | ⟨u, r⟩ | P <;> rfl
  have hP : Sub x.1.1 (XPof o.e.g β J t StP (HP := HP) O π) := hs.1
  have hB : ∀ u, Sub (XB u) (XBof o.e.g β hβ J t stp (HB := HB) O π cs u) := fun u => hs.2.1 _
  have hC : Sub x.1.2.2 (XCof o.e.g β hβ J t stp StC (HB := HB) (HC := HC) O π cs) := hs.2.2
  obtain ⟨f1, f2⟩ := fS_inj o.e.g β hβ J t StP lay stp StC (HP := HP) (HB := HB) (HC := HC) O π cs
    x.1.1 XB x.1.2.2 θ hP hB hC hθi hlay hstp
  refine nReal_le_of_inj hw _ (fun j => fS o.e.g β hβ J t lay stp (HB := HB) O π cs θ (ι j))
    (fun j hj => f1 _ (by rw [← eD j]; exact hj)) (fun j j' hj hj' e => hι ?_)
  exact f2 _ _ (by rw [← eD j]; exact hj) (by rw [← eD j']; exact hj') e
end nr
end CombX.C6Count
end
section
set_option autoImplicit false
namespace CombX.C6Mass
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.SpecPi CombX.SpecW CombX.BinsLat CombX.CombSIn CombX.PreSub
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
section mass
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP : ℕ}
  (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  (tbP tb : Trace) (ν : PMF Trace) {γ : Type} (sC : ℕ) (Ψ : PsiT g L m γ)
open Classical in
theorem sg_mass (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) :
    ∑' z, Sg g β hβ J t StP lay stp StC tbP tb ν (HP := HP) (HB := HB) (HC := HC) sC Ψ O π z =
      ∑' cs, (lpL (ρB (Λ := Λ) (m := m) ν) g.q.B) cs *
        (if OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π cs) then 1 else 0) := by
  unfold Sg
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun cs => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  split_ifs
  · exact PMF.tsum_coe _
  · simp
open Classical in
theorem sg_def (O : Oracle w) (π : Equiv.Perm (Fin g.q.n)) :
    1 - ∑' z, Sg g β hβ J t StP lay stp StC tbP tb ν (HP := HP) (HB := HB) (HC := HC) sC Ψ O π z =
      ∑' cs, (lpL (ρB (Λ := Λ) (m := m) ν) g.q.B) cs *
        (if OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π cs) then 0 else 1) := by
  rw [sg_mass]
  set P := lpL (ρB (Λ := Λ) (m := m) ν) g.q.B
  have hsum : ∑' cs, P cs * (if OblivHTSpec.GoodC jC sC (HC O)
      (ICof g β hβ J t stp (HB := HB) O π cs) then (0 : ℝ≥0∞) else 1) +
      ∑' cs, P cs * (if OblivHTSpec.GoodC jC sC (HC O)
        (ICof g β hβ J t stp (HB := HB) O π cs) then 1 else 0) = 1 := by
    rw [← ENNReal.tsum_add]
    have e : ∀ cs, P cs * (if OblivHTSpec.GoodC jC sC (HC O)
        (ICof g β hβ J t stp (HB := HB) O π cs) then (0 : ℝ≥0∞) else 1) +
        P cs * (if OblivHTSpec.GoodC jC sC (HC O)
          (ICof g β hβ J t stp (HB := HB) O π cs) then 1 else 0) = P cs := fun cs => by
      split_ifs <;> simp
    simp only [e]
    exact PMF.tsum_coe P
  have hfin : ∑' cs, P cs * (if OblivHTSpec.GoodC jC sC (HC O)
      (ICof g β hβ J t stp (HB := HB) O π cs) then (1 : ℝ≥0∞) else 0) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans_eq hsum)
  exact (ENNReal.eq_sub_of_add_eq hfin hsum).symm
theorem tsum_ind_le {P : Oracle w → Prop} [DecidablePred P] {ε : ℝ} (h : uprob P ≤ ε) :
    ∑' O, (PMF.uniformOfFintype (Oracle w)) O * (if P O then (1 : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal ε := by
  have e : ∑' O, (PMF.uniformOfFintype (Oracle w)) O * (if P O then (1 : ℝ≥0∞) else 0) =
      (PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | P O} := by
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun O => ?_
    by_cases hO : P O
    · simp [hO]
    · simp [hO]
  have hfin : (PMF.uniformOfFintype (Oracle w)).toOuterMeasure {O | P O} ≠ ⊤ := by
    rw [← e]
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' O, (PMF.uniformOfFintype (Oracle w)) O * (if P O then (1 : ℝ≥0∞) else 0)
        ≤ ∑' O, (PMF.uniformOfFintype (Oracle w)) O :=
          ENNReal.tsum_le_tsum fun O => by split_ifs <;> simp
      _ = 1 := PMF.tsum_coe _
  rw [e, ← ENNReal.ofReal_toReal hfin, uniform_prob_eq]
  exact ENNReal.ofReal_le_ofReal h
open Classical in
theorem sg_def_avg (Φ : Oracle w → Oracle w) (π : Equiv.Perm (Fin g.q.n)) (εC : ℝ)
    (hCb : ∀ (l : Fin g.q.B → Λ) (σ : Fin g.q.B → Equiv.Perm (Fin m)),
      uprob (fun O => ¬ OblivHTSpec.GoodC jC sC (HC (Φ O)) (combI (fun j =>
        stS g J (RoJ g β hβ π t) (stp := stp) (HB (Φ O)) (l j) (σ j) j))) ≤ εC) :
    ∑' O, (PMF.uniformOfFintype (Oracle w)) O *
      (1 - ∑' z, Sg g β hβ J t StP lay stp StC tbP tb ν (HP := HP) (HB := HB) (HC := HC) sC Ψ
        (Φ O) π z) ≤ ENNReal.ofReal εC := by
  simp only [sg_def]
  set P := lpL (ρB (Λ := Λ) (m := m) ν) g.q.B
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  have e : ∀ cs, ∑' O, (PMF.uniformOfFintype (Oracle w)) O * (P cs *
      (if OblivHTSpec.GoodC jC sC (HC (Φ O)) (ICof g β hβ J t stp (HB := HB) (Φ O) π cs) then
        (0 : ℝ≥0∞) else 1)) =
      P cs * ∑' O, (PMF.uniformOfFintype (Oracle w)) O *
        (if ¬ OblivHTSpec.GoodC jC sC (HC (Φ O)) (ICof g β hβ J t stp (HB := HB) (Φ O) π cs) then
          (1 : ℝ≥0∞) else 0) := fun cs => by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun O => ?_
    split_ifs <;> simp [mul_comm, mul_left_comm]
  simp only [e]
  calc ∑' cs, P cs * ∑' O, (PMF.uniformOfFintype (Oracle w)) O *
        (if ¬ OblivHTSpec.GoodC jC sC (HC (Φ O)) (ICof g β hβ J t stp (HB := HB) (Φ O) π cs) then
          (1 : ℝ≥0∞) else 0)
      ≤ ∑' cs, P cs * ENNReal.ofReal εC :=
        ENNReal.tsum_le_tsum fun cs => mul_le_mul_of_nonneg_left
          (tsum_ind_le (hCb (fun j => (cLof cs j).1) (fun j => (cLof cs j).2))) zero_le
    _ = ENNReal.ofReal εC := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end mass
end CombX.C6Mass
end
section
set_option autoImplicit false
namespace CombX.HRof
open CombX.SpecS CombX.C6Count
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.LatGe CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
variable {w : ℕ}
section outer
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff) {pB cB : ℕ} (hE : EGeo o.e.g pB cB) (he : EGOK o.e)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
  {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ₁}
  {lay₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin o.e.g.q.μ)}
  {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
  {GoodB : Oracle w → (Fin o.e.g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  (SPl : LkX o.p.MP fP jP' HPf RepP teP' LTP')
  (SBl : CombX.SpecB2 o.p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCl : LkX o.p.MC fC jC' HCf RepC teC' LTC')
  (SPe : LkX o.e.g.MP o.e.fuPe jP' HPf RepP teP' LTP')
  (SBe : CombX.SpecB2 o.e.g.MB o.e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCe : LkX o.e.g.MC o.e.fuCe jC' HCf RepC teC' LTC')
include S SBl in
theorem hR_of (adv : OblivHT.Adversary w o.e.g.q.n) (T : ℕ) {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K]
    (hBK : K * o.e.g.q.B = 2 ^ w) (hpB : o.p.B = o.e.g.q.B) (hw : 1 ≤ w)
    (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hι : Function.Injective ι) :
     ∀ (a : Lat o.e.g K) (O : Oracle w) (π : Equiv.Perm (Fin o.e.g.q.n)) (cs : List (BCo Λ m))
      (S1 S2 : Fin o.e.g.m → Elem w),
      NR o (θ₁ := θ₁) (κE₁ := κE₁) (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB)
        (LTC' := LTC') (Orun o adv hBK a O π) adv T hpB ι S1 S2
        (XPof o.e.g (βfun o.e.g a.1) adv.input a.2.1 StP (HP := fun O => O ∘ tagF τP bP)
          (Orun o adv hBK a O π) π,
         fun u => XBof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 stp
          (HB := fun O => O ∘ tagF τB bB) (Orun o adv hBK a O π) π cs (Fin.cast hpB u),
         XCof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 stp StC
          (HB := fun O => O ∘ tagF τB bB) (HC := fun O => O ∘ tagF τC bC) (Orun o adv hBK a O π) π cs)
        (fun u => LBof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 lay
          (HB := fun O => O ∘ tagF τB bB) (Orun o adv hBK a O π) π cs (Fin.cast hpB u)) :=
  fun a O π cs S1 S2 => nr_spec o (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 StP lay stp StC
    hw SBl.theta (fun hv l => (S.valid hv l).1) hstp ι hι (Orun o adv hBK a O π) (Orun o adv hBK a O π)
    adv T hpB π cs S1 S2
end outer
end CombX.HRof
end
section
set_option autoImplicit false
namespace CombX.C6Close
open OblivRAM
open scoped ENNReal
theorem t_nonneg (s N : ℕ) : (0 : ℝ) ≤ 4 * ((s + 1).factorial : ℝ) / (32 * (N : ℝ)) ^ (s + 1) := by
  positivity
open Classical in
theorem mix_close {A Ω Pm γ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Pm] [Nonempty Pm]
    (Wa : PMF A) (Gd : A → Prop) (Y : A → Ω → PMF γ) (Sπ Sf : A → Ω → Pm → PMF γ)
    (Sg : A → Ω → Pm → γ → ℝ≥0∞) (Good : A → Ω → Pm → Prop)
    (hπ : ∀ a, Gd a → ∀ O π, Good a O π → ∀ z, Sg a O π z ≤ Sπ a O π z)
    (hf : ∀ a, Gd a → ∀ O π z, Sg a O π z ≤ Sf a O π z)
    (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : ∀ a, Gd a → ∀ π, ∑' O, (PMF.uniformOfFintype Ω) O *
      (if Good a O π then (0 : ℝ≥0∞) else 1) ≤ ENNReal.ofReal δ₁)
    (h₂ : ∀ a, Gd a → ∀ π, ∑' O, (PMF.uniformOfFintype Ω) O *
      (1 - ∑' z, Sg a O π z) ≤ ENNReal.ofReal δ₂) :
    Close (Wa.bind fun a => (PMF.uniformOfFintype Ω).bind fun O =>
        if Gd a then (PMF.uniformOfFintype Pm).bind (Sπ a O) else Y a O)
      (Wa.bind fun a => (PMF.uniformOfFintype Ω).bind fun O =>
        if Gd a then (PMF.uniformOfFintype Pm).bind (Sf a O) else Y a O) (δ₁ + δ₂) := by
  set u := PMF.uniformOfFintype Pm
  set uO := PMF.uniformOfFintype Ω
  let R : A → Ω → γ → ℝ≥0∞ := fun a O z =>
    if Gd a then ∑' π, u π * (if Good a O π then Sg a O π z else 0) else Y a O z
  have hSgm : ∀ a, Gd a → ∀ O π, ∑' z, Sg a O π z ≤ 1 := fun a ha O π =>
    le_trans (ENNReal.tsum_le_tsum fun z => hf a ha O π z) (le_of_eq (PMF.tsum_coe _))
  refine Close140X.close_mix2 Wa _ _ R (fun a O z => ?_) (fun a O z => ?_) _ (by linarith)
    (fun a => ?_)
  · by_cases ha : Gd a
    · simp only [R, if_pos ha]
      rw [PMF.bind_apply]
      refine ENNReal.tsum_le_tsum fun π => mul_le_mul_of_nonneg_left ?_ zero_le
      split_ifs with hg
      · exact hπ a ha O π hg z
      · exact zero_le
    · simp only [R, if_neg ha]; exact le_rfl
  · by_cases ha : Gd a
    · simp only [R, if_pos ha]
      rw [PMF.bind_apply]
      refine ENNReal.tsum_le_tsum fun π => mul_le_mul_of_nonneg_left ?_ zero_le
      split_ifs with hg
      · exact hf a ha O π z
      · exact zero_le
    · simp only [R, if_neg ha]; exact le_rfl
  · by_cases ha : Gd a
    · simp only [R, if_pos ha]
      have step : ∀ O, 1 - ∑' z, ∑' π, u π * (if Good a O π then Sg a O π z else 0) ≤
          ∑' π, u π * ((if Good a O π then (0 : ℝ≥0∞) else 1) + (1 - ∑' z, Sg a O π z)) := by
        intro O
        rw [ENNReal.tsum_comm]
        have e : ∀ π, ∑' z, u π * (if Good a O π then Sg a O π z else 0) =
            u π * (if Good a O π then ∑' z, Sg a O π z else 0) := fun π => by
          rw [ENNReal.tsum_mul_left]
          split_ifs <;> simp
        simp only [e]
        refine le_trans (Close140X.deficit_le u _ fun π => ?_)
          (ENNReal.tsum_le_tsum fun π => mul_le_mul_of_nonneg_left ?_ zero_le)
        · split_ifs
          · exact hSgm a ha O π
          · exact zero_le
        · split_ifs
          · rw [zero_add]
          · rw [tsub_zero]; exact le_self_add
      calc ∑' O, uO O * (1 - ∑' z, ∑' π, u π * (if Good a O π then Sg a O π z else 0))
          ≤ ∑' O, uO O * ∑' π, u π *
              ((if Good a O π then (0 : ℝ≥0∞) else 1) + (1 - ∑' z, Sg a O π z)) :=
            ENNReal.tsum_le_tsum fun O => mul_le_mul_of_nonneg_left (step O) zero_le
        _ = ∑' π, u π * (∑' O, uO O * (if Good a O π then (0 : ℝ≥0∞) else 1) +
              ∑' O, uO O * (1 - ∑' z, Sg a O π z)) := by
            simp only [← ENNReal.tsum_mul_left]
            rw [ENNReal.tsum_comm]
            refine tsum_congr fun π => ?_
            rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun O => ?_
            ring
        _ ≤ ∑' π, u π * (ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂) :=
            ENNReal.tsum_le_tsum fun π =>
              mul_le_mul_of_nonneg_left (add_le_add (h₁ a ha π) (h₂ a ha π)) zero_le
        _ = ENNReal.ofReal (δ₁ + δ₂) := by
            rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.ofReal_add hδ₁ hδ₂]
    · simp only [R, if_neg ha, PMF.tsum_coe, tsub_self, mul_zero, tsum_zero]
      exact zero_le
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.LatGe CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
open CombX.SpecS
variable {w : ℕ}
end CombX.C6Close
end
section
set_option autoImplicit false
namespace CombX.C6Clip
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.SpecPi CombX.SpecW CombX.BinsLat CombX.CombSIn CombX.PreSub CombX.C6Mass CombX.PileLat
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
theorem clipF_eq {n : ℕ} {β : Type} (m : ℕ) (St : (Fin n → Option β) → Finset (Fin n))
    (hv : Fin n → Option β) (h1 : (St hv).card ≤ m) (h2 : ∀ i ∈ St hv, (hv i).isSome = true) :
    clipF m St hv = St hv := by
  unfold clipF; rw [if_pos ⟨h1, h2⟩]
theorem hvec_isSome {n j : ℕ} (F : Word w → OblivHTSpec.Bins j) (I : Fin n → Elem w) (i : Fin n) :
    (OblivHTSpec.hvec F I i).isSome = (I i).isSome := by
  simp [OblivHTSpec.hvec]
theorem clipF_hvec {n j : ℕ} (m : ℕ) (St : (Fin n → Option (OblivHTSpec.Bins j)) → Finset (Fin n))
    (F : Word w → OblivHTSpec.Bins j) (I : Fin n → Elem w)
    (h : (St (OblivHTSpec.hvec F I)).card ≤ m ∧ ∀ i ∈ St (OblivHTSpec.hvec F I), I i ≠ none) :
    clipF m St (OblivHTSpec.hvec F I) = St (OblivHTSpec.hvec F I) := by
  refine clipF_eq m St _ h.1 fun i hi => ?_
  rw [hvec_isSome]
  exact Option.isSome_iff_ne_none.mpr (h.2 i hi)
section mass
variable {HP HB HC : Oracle w → Oracle w}
variable (g : BG w) (β : ℕ → ℕ) (hβ : ∀ p, β p < g.q.B) (J : Fin g.q.n → Elem w) (t : List ℕ)
  {jP : ℕ}
  (StP : (Fin (g.q.n - g.q.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (g.q.n - g.q.nK)))
  {jB m L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  (lay : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin g.q.μ))
  (stp : (Fin g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin g.q.μ))
  {jC : ℕ} (StC : (Fin (g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (g.q.B * m)))
  (tbP tb : Trace) (ν : PMF Trace) {γ : Type} (sC : ℕ) (Ψ : PsiT g L m γ)
open Classical in
theorem sg_le_fullC (mc : ℕ) (O : Oracle w) (π : Equiv.Perm (Fin g.q.n))
    (hP : clipF mc StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O)) (pIn g β J t π)) =
      StP (OblivHTSpec.hvec (OblivHTSpec.hsh jP (HP O)) (pIn g β J t π)))
    (hC : ∀ cs, OblivHTSpec.GoodC jC sC (HC O) (ICof g β hβ J t stp (HB := HB) O π cs) →
      clipF mc StC (OblivHTSpec.hvec (OblivHTSpec.hsh jC (HC O))
        (ICof g β hβ J t stp (HB := HB) O π cs)) =
      StC (OblivHTSpec.hvec (OblivHTSpec.hsh jC (HC O)) (ICof g β hβ J t stp (HB := HB) O π cs)))
    (z : γ) :
    Sg g β hβ J t StP lay stp StC tbP tb ν (HP := HP) (HB := HB) (HC := HC) sC Ψ O π z ≤
      Sfull g β hβ J t (clipF mc StP) lay stp (clipF mc StC) tbP tb ν (HP := HP) (HB := HB)
        (HC := HC) Ψ O π z := by
  unfold Sg Sfull
  rw [PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun cs => mul_le_mul_of_nonneg_left ?_ zero_le
  split_ifs with hg
  · refine le_of_eq ?_
    simp only [specC, StPof, XPof, StCof, XCof, hP, hC cs hg]
  · exact zero_le
end mass
open Classical in
theorem mix_closeG {A Ω Pm γ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Pm] [Nonempty Pm]
    (Wa : PMF A) (Gd : A → Prop) (Y : A → Ω → PMF γ) (Sπ Sf : A → Ω → Pm → PMF γ)
    (Sg : A → Ω → Pm → γ → ℝ≥0∞) (Good : A → Ω → Pm → Prop)
    (hπ : ∀ a, Gd a → ∀ O π, Good a O π → ∀ z, Sg a O π z ≤ Sπ a O π z)
    (hf : ∀ a, Gd a → ∀ O π, Good a O π → ∀ z, Sg a O π z ≤ Sf a O π z)
    (δ₁ δ₂ : ℝ) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h₁ : ∀ a, Gd a → ∀ π, ∑' O, (PMF.uniformOfFintype Ω) O *
      (if Good a O π then (0 : ℝ≥0∞) else 1) ≤ ENNReal.ofReal δ₁)
    (h₂ : ∀ a, Gd a → ∀ π, ∑' O, (PMF.uniformOfFintype Ω) O *
      (1 - ∑' z, Sg a O π z) ≤ ENNReal.ofReal δ₂) :
    Close (Wa.bind fun a => (PMF.uniformOfFintype Ω).bind fun O =>
        if Gd a then (PMF.uniformOfFintype Pm).bind (Sπ a O) else Y a O)
      (Wa.bind fun a => (PMF.uniformOfFintype Ω).bind fun O =>
        if Gd a then (PMF.uniformOfFintype Pm).bind (Sf a O) else Y a O) (δ₁ + (δ₁ + δ₂)) := by
  refine CombX.C6Close.mix_close Wa Gd Y Sπ Sf
    (fun a O π z => if Good a O π then Sg a O π z else 0) Good
    (fun a ha O π hg z => by simp only [if_pos hg]; exact hπ a ha O π hg z)
    (fun a ha O π z => by
      split_ifs with hg
      · exact hf a ha O π hg z
      · exact zero_le)
    δ₁ (δ₁ + δ₂) hδ₁ (add_nonneg hδ₁ hδ₂) h₁ (fun a ha π => ?_)
  have e : ∀ O, (1 - ∑' z, (if Good a O π then Sg a O π z else 0)) ≤
      (if Good a O π then (0 : ℝ≥0∞) else 1) + (1 - ∑' z, Sg a O π z) := by
    intro O
    split_ifs with hg
    · simp
    · simp
  calc ∑' O, (PMF.uniformOfFintype Ω) O * (1 - ∑' z, (if Good a O π then Sg a O π z else 0))
      ≤ ∑' O, (PMF.uniformOfFintype Ω) O * ((if Good a O π then (0 : ℝ≥0∞) else 1) +
          (1 - ∑' z, Sg a O π z)) :=
        ENNReal.tsum_le_tsum fun O => mul_le_mul_of_nonneg_left (e O) zero_le
    _ = ∑' O, (PMF.uniformOfFintype Ω) O * (if Good a O π then (0 : ℝ≥0∞) else 1) +
          ∑' O, (PMF.uniformOfFintype Ω) O * (1 - ∑' z, Sg a O π z) := by
        rw [← ENNReal.tsum_add]; exact tsum_congr fun O => mul_add _ _ _
    _ ≤ ENNReal.ofReal δ₁ + ENNReal.ofReal δ₂ := add_le_add (h₁ a ha π) (h₂ a ha π)
    _ = ENNReal.ofReal (δ₁ + δ₂) := (ENNReal.ofReal_add hδ₁ hδ₂).symm
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.PileIn CombX.SubIn CombX.Loop CombX.LoopPi CombX.PiF CombX.BinLat CombX.PileLat CombX.LatGe CombX.Real140 CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe CombX.HybPost CombX.BinsLat CombX.BinLift CombX.CombBuild CombX.CombSIn CombX.LkB CombX.Close140C CombX.BadG OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW CombX.SpecPi CombX.HybS CombX.HybPost
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
open CombX.SpecS
variable {w : ℕ}
section outer
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff) {pB cB : ℕ} (hE : EGeo o.e.g pB cB) (he : EGOK o.e)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
  {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ₁}
  {lay₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin o.e.g.q.μ)}
  {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
  {GoodB : Oracle w → (Fin o.e.g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  (SPl : LkX o.p.MP fP jP' HPf RepP teP' LTP')
  (SBl : CombX.SpecB2 o.p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCl : LkX o.p.MC fC jC' HCf RepC teC' LTC')
  (SPe : LkX o.e.g.MP o.e.fuPe jP' HPf RepP teP' LTP')
  (SBe : CombX.SpecB2 o.e.g.MB o.e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCe : LkX o.e.g.MC o.e.fuCe jC' HCf RepC teC' LTC')
open Classical in
include hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe in
theorem real_fullC (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    (adv : OblivHT.Adversary w o.e.g.q.n) (hJ : DistinctKeys adv.input) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
      x 1 ≠ wd w o.e.g.q.domD)
    (hμ : o.e.g.q.μ < 2 ^ w)
    (hP0 : ∀ O X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ O ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ O X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hpbP : o.p.bP = o.e.g.q.ovA) (hpSP : o.p.SpP = o.e.g.SpP) (hpbB : o.p.bB = o.e.g.q.binA)
    (hpSB : o.p.SpB = o.e.g.q.st) (hpB : o.p.B = o.e.g.q.B) (hpbC : o.p.bC = o.e.g.bC)
    (hpSC : o.p.SpC = o.e.g.SpC)
    (hlay : o.p.bB + o.p.B * o.p.SpB ≤ o.p.bP ∧ o.p.bP + o.p.SpP ≤ o.p.bC)
    (haP : ∀ a, ∀ e ∈ LTP' a, e.2 < o.p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < o.p.SpB) (haC : ∀ c, ∀ e ∈ LTC' c, e.2 < o.p.SpC)
    (hbL : ∀ a b c, (LTP' a).length + (LTB b).length + (LTC' c).length ≤ o.p.Cl)
    (hX : o.e.g.bC + o.e.g.SpC ≤ o.e.XA + 3 * o.e.NT)
    (htP : ∀ a ∈ teP', a.2 < o.e.g.SpP) (htB : ∀ a ∈ teB, a.2 < o.e.g.q.st)
    (htC : ∀ a ∈ teC', a.2 < o.e.g.SpC)
    (hcn : teP'.length + o.e.g.q.B * teB.length + teC'.length + K330 o.e < o.e.g.C)
    (hsP : 3 * (o.e.g.q.n - o.e.g.q.nK) ≤ o.e.g.SpP)
    (hbP3 : 3 * o.e.g.q.n ≤ o.p.bB) (hl : Lay o.e (3 * o.e.g.q.n))
    (hfL : fL fP fB fC ≤ fuel) (hfE : 1 + F300 o.e ≤ fuel)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < o.e.g.q.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < o.e.g.SpP) (htb : ∀ e ∈ tb, e.2 < o.e.g.SpC)
    (hb : c1 o.e.g + 2 * (ccTC w o.e.g.q.n).cost + KRD o.e.g + tbP.length + o.e.g.q.B * TB +
      2 * (2 * o.e.g.NI) + tb.length + K200 o.e.g < o.e.g.C)
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hmP : 16 * (o.e.g.q.n - o.e.g.q.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w) (hmB : 16 * o.e.g.q.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w) (hmC : 16 * (o.e.g.q.B * m) ≤ 2 ^ jC)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hqP : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τP bP)
    (hqB : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τB bB)
    (hqC : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τC bC)
    (Y : Lat o.e.g K → Oracle w → PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)))
    (hmPe : mP = o.e.g.m) (hmCe : mC = o.e.g.m)
    (hpB' : pB = o.e.g.q.ovA + 3 * (o.e.g.q.n - o.e.g.q.nK))
    (hszP : 3 * (o.e.g.q.n - o.e.g.q.nK) + 3 * o.e.g.m ≤ o.e.g.SpP)
    (hcB : cB = o.e.g.bC + 3 * (o.e.g.q.B * m)) (hszC : 3 * (o.e.g.q.B * m) + 3 * o.e.g.m ≤ o.e.g.SpC)
    (hst : 3 * o.e.g.q.μ ≤ o.e.g.q.st) (ho : EOGeo o.e) (hn : o.e.g.q.n ≤ o.e.NT)
    (hs : ∀ a < 3 * o.e.g.q.n, o.e.srcO a = o.e.XA + a)
    (hSG : SrcGeo o.e (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m))
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hA : EAGeo o.e (sRof o.e ι))
    (hι : Function.Injective ι) :
    Close (realExpX o.e.g.m o.e.g.m (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel adv T)
      ((Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK).bind fun a =>
        (PMF.uniformOfFintype (Oracle w)).bind fun O =>
          if GdL o.e.g a then (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind
            (fun π => CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1
              (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
              (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
              (HC := fun O => O ∘ tagF τC bC)
              (PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
                (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
                (Orun o adv hBK a O π) adv T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
              (Orun o adv hBK a O π) π)
          else Y a O)
      (del140 o.e.g sP s sC m + uprob (fun p : (Fin o.e.g.q.n → Fin o.e.g.q.B) ×
          (Fin o.e.g.q.nK → Fin o.e.g.q.B) => ¬ GLoad o.e.g.q.μ p.1 p.2) +
        (del140 o.e.g sP s sC m + del140 o.e.g sP s sC m)) := by
  have hw1 : 1 ≤ w := le_trans (by decide : 1 ≤ 16) hk.hw
  obtain ⟨Sπ, hcl, hle⟩ := real_specS o hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe fuel
    hfuel adv hJ T hBK hdom hdD hsub hμ hP0 hB0 hC0 hpbP hpSP hpbB hpSB hpB hpbC hpSC hlay haP haB
    haC hbL hX htP htB htC hcn hsP hbP3 hl hfL hfE TB hν htbP htb hb hjP hbP hmP hjB hbB hmB hjC hbC
    hmC hdisj hqP hqB hqC Y hmPe hmCe hpB' hszP hcB hszC hst ho hn hs hSG ι hA
    (CombX.HRof.hR_of o S SBl adv T hBK hpB hw1 hstp ι hι)
  set δ₁ : ℝ := 4 * ((sP + 1).factorial : ℝ) / (32 * ((o.e.g.q.n - o.e.g.q.nK : ℕ) : ℝ)) ^ (sP + 1) +
      o.e.g.q.B * (4 * ((s + 1).factorial : ℝ) / (32 * (o.e.g.q.μ : ℝ)) ^ (s + 1)) with hδ₁
  set δ₂ : ℝ := 4 * ((sC + 1).factorial : ℝ) / (32 * ((o.e.g.q.B * m : ℕ) : ℝ)) ^ (sC + 1) with hδ₂
  have hd1 : (0 : ℝ) ≤ δ₁ :=
    add_nonneg (CombX.C6Close.t_nonneg _ _) (mul_nonneg (Nat.cast_nonneg _) (CombX.C6Close.t_nonneg _ _))
  have hd2 : (0 : ℝ) ≤ δ₂ := CombX.C6Close.t_nonneg _ _
  have hdel : del140 o.e.g sP s sC m = δ₁ + δ₂ := rfl
  refine OblivRAMLib.close_mono (OblivRAMLib.close_trans (δ := δ₁ + (δ₁ + δ₂)) hcl ?_) ?_
  swap
  · rw [hdel]; linarith
  refine mix_closeG (Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK) (GdL o.e.g) Y Sπ
    (fun a O π => CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1
      (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
      (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
      (HC := fun O => O ∘ tagF τC bC)
      (PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
        (Orun o adv hBK a O π) adv T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
      (Orun o adv hBK a O π) π)
    (fun a O π z => Sg o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 StP lay stp StC
      tbP tb ν (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
      (HC := fun O => O ∘ tagF τC bC) sC
      (PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
        (Orun o adv hBK a O π) adv T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
      (Orun o adv hBK a O π) π z)
    (fun a O π => Good140 (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB) o.e.g
      (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 (jP := jP) (sP := sP) (jB := jB) (s := s)
      (Orun o adv hBK a O π) π)
    (fun a ha O π hg z => hle a ha O π hg z)
    (fun a _ O π hg z => ?_) δ₁ δ₂ hd1 hd2 (fun a _ π => ?_) (fun a _ π => ?_)
  ·
    refine sg_le_fullC (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
      (HC := fun O => O ∘ tagF τC bC) o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1
      StP lay stp StC tbP tb ν sC _ o.e.g.m (Orun o adv hBK a O π) π ?_ ?_ z
    · refine clipF_hvec o.e.g.m StP _ _ ?_
      have h1 := SP.stash (Orun o adv hBK a O π) (pIn o.e.g (βfun o.e.g a.1) adv.input a.2.1 π)
        (pIn_distinct o.e.g (βfun o.e.g a.1) adv.input a.2.1 π hJ) hg.1
      rw [hmPe] at h1
      exact h1
    · intro cs hgc
      refine clipF_hvec o.e.g.m StC _ _ ?_
      have hD : DistinctKeys (ICof o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1 stp
          (HB := fun O => O ∘ tagF τB bB) (Orun o adv hBK a O π) π cs) :=
        combI_distinct o.e.g adv.input hJ (RoJ o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) π a.2.1)
          (fun j => stp (OblivHTSpec.hvec (OblivHTSpec.hsh jB ((Orun o adv hBK a O π) ∘ tagF τB bB))
            (Xb o.e.g adv.input (RoJ o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) π a.2.1) j))
            (cLof cs j).1 ∘ ⇑(cLof cs j).2)
          (fun j p p' i h1 h2 => (cLof cs j).2.injective (hstp _ _ _ _ i h1 h2))
      have h1 := SC.stash (Orun o adv hBK a O π) _ hD hgc
      rw [hmCe] at h1
      exact h1
  ·
    classical
    rw [Close140X.sum_ind]
    refine le_trans (MeasureTheory.measure_mono (t := {O | ¬ OblivHTSpec.GoodC jP sP
        ((fun O => O ∘ tagF τP bP) (Orun o adv hBK a O π)) (pIn o.e.g (βfun o.e.g a.1) adv.input a.2.1 π)} ∪
        {O | ∃ j : Fin o.e.g.q.B, ¬ OblivHTSpec.GoodC jB s ((fun O => O ∘ tagF τB bB) (Orun o adv hBK a O π))
          (Xb o.e.g adv.input (RoJ o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) π a.2.1) j)}) ?_)
      (le_trans (MeasureTheory.measure_union_le _ _) ?_)
    · intro O hO
      simp only [Set.mem_ofPred_eq, Good140, not_and_or, not_forall] at hO
      exact hO
    · rw [Close140X.unif_outer, Close140X.unif_outer, ← ENNReal.ofReal_add (OblivRAMLib.uprob_nonneg _)
        (OblivRAMLib.uprob_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
      · exact pile_bad hw1 o.e.g (βfun o.e.g a.1) adv.input hJ a.2.1 π hjP τP bP hbP hmP
          (qR o.e.g.q.qA adv.input) hqP _
      · exact bins_bad hw1 o.e.g adv.input hJ (RoJ o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) π a.2.1)
          hjB τB bB hbB hmB (qR o.e.g.q.qA adv.input) hqB _
  ·
    have key := CombX.C6Mass.sg_def_avg o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1
      StP lay stp StC tbP tb ν (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
      (HC := fun O => O ∘ tagF τC bC) sC
      (PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
        (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
        (Orun o adv hBK a (Classical.arbitrary (Oracle w)) π) adv T (trAll o.e.g.q (βfun o.e.g a.1))
        hpB hn ι)
      (fun O => Orun o adv hBK a O π) π
      (4 * ((sC + 1).factorial : ℝ) / (32 * ((o.e.g.q.B * m : ℕ) : ℝ)) ^ (sC + 1))
      (fun l σ => combS_bad hw1 o.e.g adv.input hJ (RoJ o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) π a.2.1)
        stp hstp l σ hjC τB bB τC bC hbC hdisj hmC (qR o.e.g.q.qA adv.input) hqB hqC _)
    refine le_trans (le_of_eq (tsum_congr fun O => ?_)) key
    rw [CombX.C6Mass.sg_def, CombX.C6Mass.sg_def]
end outer
end CombX.C6Clip
end
section
set_option autoImplicit false
namespace CombX.C6XS
open OblivRAM OblivHT OblivHT2 CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.SubIn CombX.PileLat CombX.RoleMem CombX.CombSIn
variable {w n : ℕ}
def SubK (s : Elem w → Elem w) (κ : Word w → Word w) : Prop :=
  ∀ e, (s e).map Prod.fst = (e.map Prod.fst).map κ
section gen
variable {s : Elem w → Elem w} {κ : Word w → Word w}
theorem SubK.isSome (hs : SubK s κ) (e : Elem w) : (s e).isSome = e.isSome := by
  have := congrArg Option.isSome (hs e)
  simpa using this
end gen
end CombX.C6XS
end
section
namespace OblivRAMLib.CkPeel
variable {n : ℕ} (b : Fin n → Fin 2 → ℕ)
def held (st : Fin n → ℕ) (i : Fin n) (v : ℕ) : Prop :=
  (st i = 2 ∧ b i 0 = v) ∨ (st i = 3 ∧ b i 1 = v)
instance instFlatC10 (st : Fin n → ℕ) (i : Fin n) (v : ℕ) : Decidable (held b st i v) := by
  unfold held; infer_instance
end OblivRAMLib.CkPeel
end
section
namespace OblivRAMLib.CkLevel
open OblivCircuit OptCompact OptCompactLib
open OblivRAMLib.CkPeel
variable {w : ℕ}
theorem pos_split {n p : ℕ} (hp : p < 2 * n) : ∃ (i : Fin n) (t : Fin 2), p = 2 * i + t :=
  ⟨⟨p / 2, by omega⟩, ⟨p % 2, by omega⟩, by simp; omega⟩
theorem card_pos (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 * n)).filter P).card =
      (Finset.univ.filter fun x : Fin n × Fin 2 => P (2 * x.1 + x.2)).card := by
  symm
  apply Finset.card_bij (fun x _ => 2 * (x.1 : ℕ) + x.2)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hx ⊢
    exact ⟨by have := x.1.2; have := x.2.2; omega, hx⟩
  · intro x _ y _ h
    have h1 : (x.1 : ℕ) = y.1 := by have := x.2.2; have := y.2.2; omega
    have h2 : (x.2 : ℕ) = y.2 := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨i, t, rfl⟩ := pos_split hp.1
    exact ⟨(i, t), by simp [hp.2], rfl⟩
def gz : Word w := Word.zero w
def heavyB (N p : ℕ) (l : List (Word w)) : Prop :=
  ∃ a < 4, 3 ≤ p + a ∧ p + a < N ∧ l.getD a gz = l.getD 3 gz ∧ l.getD (a + 3) gz = l.getD 3 gz
instance instFlatC11 (N p : ℕ) (l : List (Word w)) : Decidable (heavyB N p l) := by
  unfold heavyB; infer_instance
end OblivRAMLib.CkLevel
end
section
namespace OblivRAMLib2.CLook4
open OblivRAM OblivHT OblivRAMLib
open OblivRAMLib2.ScanHT2
variable {w : ℕ}
def iQ : Fin (960 + 3) := 13
def mtc (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r iQ = one w
instance instFlatC12 (r : Rg w) : Decidable (mtc r) := by unfold mtc; infer_instance
end OblivRAMLib2.CLook4
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxMach
open OblivRAMLib
open OblivRAM OblivHT OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3
variable {w K : ℕ}
def hph : Fin (960 + 3) := 20
def hk : Fin (960 + 3) := 22
end OblivRAMLib2.CkxMach
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3 OblivRAMLib2.CkxMach
variable {w K : ℕ}
theorem run_prefix {M : Machine w K} {O : Oracle w} {r : Regs w K} {m : Mem w} {r' : Regs w K}
    {m' : Mem w} {t : Trace} {k : ℕ} (h : DetExec M O r m r' m' t k) :
    ∀ f, M.run O (f + k) r m =
      (M.run O f r' m').map (Option.map fun x => (x.1, x.2.1, t ++ x.2.2)) := by
  induction h with
  | refl r m =>
    intro f
    simp only [add_zero, List.nil_append]
    have : (Option.map fun x : Regs w K × Mem w × Trace => (x.1, x.2.1, x.2.2)) = id := by
      funext o; cases o <;> rfl
    rw [this, PMF.map_id]
  | @read r m a nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_read M O _ _ _ hs, ih f,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  | @write r m a v nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_write M O _ _ _ hs, ih f,
      PMF.map_comp]
    congr 1; funext o; cases o <;> rfl
  | @skip r m hk nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_skip M O _ _ _ hs, ih f]
  | @query r m x nx r' m' t k hs _ ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega, Machine.run_succ_query M O _ _ _ hs, ih f]
end OblivRAMLib2.CkxM
end
open OblivRAM OblivHT OblivHT2

-- ===== solution =====
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.SpecPi CombX.SpecW CombX.BinsLat
  CombX.CombSIn CombX.PreSub CombX.C6Mass CombX.PileLat
open OblivCircuit (uprob)
open scoped ENNReal
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins
  CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub
  CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat
  CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.Close140 CombX.Close140X CombX.CoarseGe
  CombX.HybPost CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140C CombX.BadG
  OblivRAMLib2.Retag SmallX.EmbedR960 CombX.Wrap CombX.Close140A CombX.OutM CombX.PostQ
  CombX.Outer140 CombX.Fact0I CombX.RealClose CombX.ExtG CombX.ExpORP CombX.ExtJunk CombX.LkJunk
  CombX.PostJunk CombX.RealCloseQ CombX.Load CombX.ExtTail CombX.ExtRec CombX.ExtSrc CombX.SpecW
  CombX.SpecPi CombX.HybS CombX.HybPost
open OblivCircuit (Rec readRecs Circuit)
open scoped ENNReal
open OblivCircuit (uprob)
open CombX.SpecS
open CombX CombX.C6Clip

variable {w : ℕ}
variable {w : ℕ}
variable (o : OG w) (hk : OGOK o) (hg : BGOK o.e.g)
  {τP bP τB bB τC bC : ℕ}
  {jP mP sP : ℕ}
  {RepP : Oracle w → (Fin (o.e.g.q.n - o.e.g.q.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (o.e.g.q.n - o.e.g.q.nK) → Option (OblivHTSpec.Bins jP)) →
    Finset (Fin (o.e.g.q.n - o.e.g.q.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  (SP : OblivHTSpec.CuckooSpec o.e.g.MP (fun O => O ∘ tagF τP bP) o.e.g.fuP jP mP sP RepP StP tbP
    teP LTP)
  {jB m s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ}
  {lay : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp : (Fin o.e.g.q.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin m → Option (Fin o.e.g.q.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin o.e.g.q.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin o.e.g.q.μ)) → (Fin o.e.g.q.μ → Elem w) → Regs w 960 →
    Mem w → Prop}
  {te : Trace} {LT : OblivHTSpec.Bins jB → Trace}
  (S : OblivHTSpec.BinSpec o.e.g.MB (fun O => O ∘ tagF τB bB) o.e.g.fuBn jB m s L Λ act lay stp ν Z
    κE θ' Rep te LT)
  (hstp : ∀ hv l p p' i, stp hv l p = some i → stp hv l p' = some i → p = p')
  {cOff : ℕ} (hCG : CGeo o.e.g m cOff) {pB cB : ℕ} (hE : EGeo o.e.g pB cB) (he : EGOK o.e)
  {jC mC sC : ℕ} {RepC : Oracle w → (Fin (o.e.g.q.B * m) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (o.e.g.q.B * m) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (o.e.g.q.B * m))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
  (SC : OblivHTSpec.CuckooSpec o.e.g.MC (fun O => O ∘ tagF τC bC) o.e.g.fuC jC mC sC RepC StC tb
    teC LTC)
  {fP jP' fB m₁B fC jC' : ℕ} {HPf : Oracle w → Word w → Fin (2 ^ jP') × Fin (2 ^ jP')}
  {teP' : Trace} {LTP' : Fin (2 ^ jP') × Fin (2 ^ jP') → Trace}
  {HBf : Oracle w → Word w → SmallX.Bins jB}
  {Λ₁ : Type} [iF₁ : Fintype Λ₁] [iN₁ : Nonempty Λ₁] {act₁ : Equiv.Perm (Fin o.e.g.q.μ) → Equiv.Perm Λ₁}
  {lay₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin L → Option (Fin o.e.g.q.μ)}
  {stp₁ : (Fin o.e.g.q.μ → Option (SmallX.Bins jB)) → Λ₁ → Fin m₁B → Option (Fin o.e.g.q.μ)}
  {ν₁ : PMF Trace} {Z₁ : Type} {κE₁ : (Fin L → Bool) → PMF Z₁}
  {θ₁ : (Fin L → Bool) → Z₁ → Fin o.e.g.q.μ → Option (Fin L)}
  {GoodB : Oracle w → (Fin o.e.g.q.μ → Elem w) → Prop} {teB : Trace} {LTB : SmallX.Bins jB → Trace}
  {HCf : Oracle w → Word w → Fin (2 ^ jC') × Fin (2 ^ jC')}
  {teC' : Trace} {LTC' : Fin (2 ^ jC') × Fin (2 ^ jC') → Trace}
  (SPl : LkX o.p.MP fP jP' HPf RepP teP' LTP')
  (SBl : CombX.SpecB2 o.p.MB fB jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCl : LkX o.p.MC fC jC' HCf RepC teC' LTC')
  (SPe : LkX o.e.g.MP o.e.fuPe jP' HPf RepP teP' LTP')
  (SBe : CombX.SpecB2 o.e.g.MB o.e.fuBe jB m₁B L HBf Λ₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ Rep GoodB teB LTB)
  (SCe : LkX o.e.g.MC o.e.fuCe jC' HCf RepC teC' LTC')

open Classical in
include hk hg SP S hstp hCG hE he SC SPl SBl SCl SPe SBe SCe in
theorem solution (fuel : ℕ) (hfuel : fuel = 1 + F100 o.e.g)
    (adv : OblivHT.Adversary w o.e.g.q.n) (hJ : DistinctKeys adv.input) (T : ℕ)
    {K : ℕ} [iB : NeZero o.e.g.q.B] [iK : NeZero K] (hBK : K * o.e.g.q.B = 2 ^ w)
    (hdom : CombX.Look.wd w o.e.g.q.dom ≠ CombX.Look.wd w o.e.g.q.domD)
    (hdD : wd w o.p.dom ≠ wd w o.e.g.q.domD)
    (hsub : ∀ r c, PO o r = some c → ∀ ri x nx, c.M.step ri = .query x nx →
      x 1 ≠ wd w o.e.g.q.domD)
    (hμ : o.e.g.q.μ < 2 ^ w)
    (hP0 : ∀ O X r m, RepP O X r m → RepP O X (fun _ => Word.zero w) m)
    (hB0 : ∀ O ℓ X r m, Rep O ℓ X r m → Rep O ℓ X (fun _ => Word.zero w) m)
    (hC0 : ∀ O X r m, RepC O X r m → RepC O X (fun _ => Word.zero w) m)
    (hpbP : o.p.bP = o.e.g.q.ovA) (hpSP : o.p.SpP = o.e.g.SpP) (hpbB : o.p.bB = o.e.g.q.binA)
    (hpSB : o.p.SpB = o.e.g.q.st) (hpB : o.p.B = o.e.g.q.B) (hpbC : o.p.bC = o.e.g.bC)
    (hpSC : o.p.SpC = o.e.g.SpC)
    (hlay : o.p.bB + o.p.B * o.p.SpB ≤ o.p.bP ∧ o.p.bP + o.p.SpP ≤ o.p.bC)
    (haP : ∀ a, ∀ e ∈ LTP' a, e.2 < o.p.SpP)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < o.p.SpB) (haC : ∀ c, ∀ e ∈ LTC' c, e.2 < o.p.SpC)
    (hbL : ∀ a b c, (LTP' a).length + (LTB b).length + (LTC' c).length ≤ o.p.Cl)
    (hX : o.e.g.bC + o.e.g.SpC ≤ o.e.XA + 3 * o.e.NT)
    (htP : ∀ a ∈ teP', a.2 < o.e.g.SpP) (htB : ∀ a ∈ teB, a.2 < o.e.g.q.st)
    (htC : ∀ a ∈ teC', a.2 < o.e.g.SpC)
    (hcn : teP'.length + o.e.g.q.B * teB.length + teC'.length + K330 o.e < o.e.g.C)
    (hsP : 3 * (o.e.g.q.n - o.e.g.q.nK) ≤ o.e.g.SpP)
    (hbP3 : 3 * o.e.g.q.n ≤ o.p.bB) (hl : Lay o.e (3 * o.e.g.q.n))
    (hfL : fL fP fB fC ≤ fuel) (hfE : 1 + F300 o.e ≤ fuel)
    (TB : ℕ) (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < o.e.g.q.st) ∧ tr.length ≤ TB)
    (htbP : ∀ e ∈ tbP, e.2 < o.e.g.SpP) (htb : ∀ e ∈ tb, e.2 < o.e.g.SpC)
    (hb : c1 o.e.g + 2 * (ccTC w o.e.g.q.n).cost + KRD o.e.g + tbP.length + o.e.g.q.B * TB +
      2 * (2 * o.e.g.NI) + tb.length + K200 o.e.g < o.e.g.C)
    (hjP : jP ≤ w) (hbP : bP + 2 ≤ 2 ^ w) (hmP : 16 * (o.e.g.q.n - o.e.g.q.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hbB : bB + 2 ≤ 2 ^ w) (hmB : 16 * o.e.g.q.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hbC : bC + 2 ≤ 2 ^ w) (hmC : 16 * (o.e.g.q.B * m) ≤ 2 ^ jC)
    (hdisj : ∀ x, x ∈ tagS (w := w) τB bB → x ∉ tagS (w := w) τC bC)
    (hqP : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τP bP)
    (hqB : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τB bB)
    (hqC : ∀ p, qR o.e.g.q.qA adv.input p ∉ tagS τC bC)
    (Y : Lat o.e.g K → Oracle w → PMF (Option (OutcomeX w o.e.g.q.n o.e.g.m o.e.g.m)))
    (hmPe : mP = o.e.g.m) (hmCe : mC = o.e.g.m)
    (hpB' : pB = o.e.g.q.ovA + 3 * (o.e.g.q.n - o.e.g.q.nK))
    (hszP : 3 * (o.e.g.q.n - o.e.g.q.nK) + 3 * o.e.g.m ≤ o.e.g.SpP)
    (hcB : cB = o.e.g.bC + 3 * (o.e.g.q.B * m)) (hszC : 3 * (o.e.g.q.B * m) + 3 * o.e.g.m ≤ o.e.g.SpC)
    (hst : 3 * o.e.g.q.μ ≤ o.e.g.q.st) (ho : EOGeo o.e) (hn : o.e.g.q.n ≤ o.e.NT)
    (hs : ∀ a < 3 * o.e.g.q.n, o.e.srcO a = o.e.XA + a)
    (hSG : SrcGeo o.e (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.μ (o.e.g.q.B * m))
    (ι : Fin o.e.NT → SrcI (o.e.g.q.n - o.e.g.q.nK) o.e.g.q.B o.e.g.q.μ (o.e.g.q.B * m))
    (hA : EAGeo o.e (sRof o.e ι))
    (hι : Function.Injective ι) :
    Close (realExpX o.e.g.m o.e.g.m (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel adv T)
      ((Wa o.e.g.q.n o.e.g.q.B K o.e.g.q.nK).bind fun a =>
        (PMF.uniformOfFintype (Oracle w)).bind fun O =>
          if GdL o.e.g a then (PMF.uniformOfFintype (Equiv.Perm (Fin o.e.g.q.n))).bind
            (fun π => CombX.C6Mass.Sfull o.e.g (βfun o.e.g a.1) (βfun_lt o.e.g a.1) adv.input a.2.1
              (clipF o.e.g.m StP) lay stp (clipF o.e.g.m StC) tbP tb ν
              (HP := fun O => O ∘ tagF τP bP) (HB := fun O => O ∘ tagF τB bB)
              (HC := fun O => O ∘ tagF τC bC)
              (PsiR o (HPf := HPf) (HBf := HBf) (HCf := HCf) (LTP' := LTP') (LTB := LTB) (LTC' := LTC')
                (teP' := teP') (teB := teB) (teC' := teC') (κE₁ := κE₁) (θ₁ := θ₁)
                (Orun o adv hBK a O π) adv T (trAll o.e.g.q (βfun o.e.g a.1)) hpB hn ι)
              (Orun o adv hBK a O π) π)
          else Y a O)
      (del140 o.e.g sP s sC m + uprob (fun p : (Fin o.e.g.q.n → Fin o.e.g.q.B) ×
          (Fin o.e.g.q.nK → Fin o.e.g.q.B) => ¬ GLoad o.e.g.q.μ p.1 p.2) +
        (del140 o.e.g sP s sC m + del140 o.e.g sP s sC m)) :=
  @CombX.C6Clip.real_fullC w o hk hg τP bP τB bB τC bC jP mP sP RepP StP tbP teP LTP SP jB m s L Λ iF iN act lay stp ν Z κE θ' Rep te LT S hstp cOff hCG pB cB hE he jC mC sC RepC StC tb teC LTC SC fP jP' fB m₁B fC jC' HPf teP' LTP' HBf Λ₁ iF₁ iN₁ act₁ lay₁ stp₁ ν₁ Z₁ κE₁ θ₁ GoodB teB LTB HCf teC' LTC' SPl SBl SCl SPe SBe SCe fuel hfuel adv hJ T K iB iK hBK hdom hdD hsub hμ hP0 hB0 hC0 hpbP hpSP hpbB hpSB hpB hpbC hpSC hlay haP haB haC hbL hX htP htB htC hcn hsP hbP3 hl hfL hfE TB hν htbP htb hb hjP hbP hmP hjB hbB hmB hjC hbC hmC hdisj hqP hqB hqC Y hmPe hmCe hpB' hszP hcB hszC hst ho hn hs hSG ι hA hι
