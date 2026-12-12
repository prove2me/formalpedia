-- Prove2me | solution 1 for OptHT.comb_ht_xa
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-11T23:14:58.549406+00:00
-- url     : https://prove2.me/submissions/9845c8c4-7586-45d2-8232-bb404049bf64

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
import Definitions.hex_89.hex_1b.Def_OblivHTXA
import Definitions.hex_9e.hex_cc.Def_CombHT
import Theorems.hex_22.hex_da.Thm_OptCompact_tight_compaction
import Theorems.hex_c2.hex_7b.Thm_OptShuffle_intersperse_rd
import Theorems.hex_03.hex_e4.Thm_OptCompact_distribution
import Theorems.hex_74.hex_c9.Thm_OptHT_cuckoo_x_spec
import Theorems.hex_23.hex_34.Thm_OptHT_small_x_spec
import Theorems.hex_52.hex_cc.Thm_OptHT_cuckoo_ht_x_trace
import Theorems.hex_5d.hex_21.Thm_OptHT_comb_secure_inst_xa
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w K K' : ℕ}
def sh (A D a : ℕ) : ℕ := if a < A then a else a + D
def ush (A D a : ℕ) : ℕ := if a < A then a else a - D
theorem ush_sh (A D a : ℕ) : ush A D (sh A D a) = a := by
  unfold ush sh; split_ifs <;> omega
theorem sh_inj (A D : ℕ) : Function.Injective (sh A D) := fun a b h => by
  have := congrArg (ush A D) h; rwa [ush_sh, ush_sh] at this
theorem sh_not_mid (A D a : ℕ) : ¬ (A ≤ sh A D a ∧ sh A D a < A + D) := by
  unfold sh; split_ifs <;> omega
theorem sh_lt (A D a Sp : ℕ) (h : a < Sp) : sh A D a < Sp + D := by
  unfold sh; split_ifs <;> omega
def shT (A D : ℕ) (t : Trace) : Trace := t.map fun e => (e.1, sh A D e.2)
def ushT (A D : ℕ) (t : Trace) : Trace := t.map fun e => (e.1, ush A D e.2)
theorem ushT_shT (A D : ℕ) (t : Trace) : ushT A D (shT A D t) = t := by
  unfold ushT shT; rw [List.map_map]
  conv_rhs => rw [← List.map_id t]
  exact List.map_congr_left fun e _ => by simp [ush_sh]
theorem shT_length (A D : ℕ) (t : Trace) : (shT A D t).length = t.length := by simp [shT]
def mg (A D : ℕ) (mem' : Mem w) (m : Mem w) : Mem w := fun a =>
  if a < A then m a else if a < A + D then mem' a else m (a - D)
theorem mg_comp (A D : ℕ) (mem' m : Mem w) : mg A D mem' m ∘ sh A D = m := by
  funext a; simp only [Function.comp, mg, sh]; split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem mg_self (A D : ℕ) (mem' : Mem w) : mg A D mem' (mem' ∘ sh A D) = mem' := by
  funext a; simp only [Function.comp, mg, sh]; split_ifs <;> first | rfl | omega | (congr 1; omega)
theorem mg_update (A D : ℕ) (mem' m : Mem w) (a : ℕ) (v : Word w) :
    mg A D (Function.update mem' (sh A D a) v) m = mg A D mem' m := by
  funext b; simp only [mg]
  split_ifs with h1 h2
  · rfl
  · rw [Function.update_of_ne]
    intro e; exact sh_not_mid A D a ⟨by rw [← e]; omega, by rw [← e]; exact h2⟩
  · rfl
theorem update_comp_sh (A D : ℕ) (mem' : Mem w) (a : ℕ) (v : Word w) :
    Function.update mem' (sh A D a) v ∘ sh A D = Function.update (mem' ∘ sh A D) a v := by
  funext b; simp only [Function.comp]
  by_cases h : b = a
  · subst h; simp
  · rw [Function.update_of_ne (fun e => h (sh_inj A D e)), Function.update_of_ne h]; rfl
variable (hK : K ≤ K')
theorem rd_ext (r' : Regs w K') (r : Regs w K) : rd hK (ext r' r) = r := by
  funext i; simp [rd, ext, i.isLt]
theorem ext_ext (r' : Regs w K') (r1 r2 : Regs w K) : ext (ext r' r1) r2 = ext r' r2 := by
  funext i; simp only [ext]; split_ifs <;> rfl
theorem ext_rd (r' : Regs w K') : ext r' (rd hK r') = r' := by
  funext i; simp only [ext, rd]; split_ifs <;> rfl
theorem rd_setIn (r' : Regs w K') (x : Fin 3 → Word w) : rd hK (setIn r' x) = setIn (rd hK r') x := by
  funext i; simp [rd, setIn]
theorem ext_lo (r' : Regs w K') (r : Regs w K) (i : Fin (K' + 3)) (hi : (i : ℕ) < 3) :
    ext r' r i = r ⟨i, by omega⟩ := by
  simp only [ext]; rw [dif_pos (by omega)]
theorem answer_ext (r' : Regs w K') (r : Regs w K) : answer (ext r' r) = answer r := by
  have h0 := ext_lo r' r 0 (by simp)
  have h1 := ext_lo r' r 1 (by simp)
  simp only [answer]
  rw [h0, h1]; rfl
def wrapM (A D : ℕ) (M : Machine w K) : Machine w K' where
  step r' := match M.step (rd hK r') with
    | .read a nx => .read (sh A D a) (fun v => ext r' (nx v))
    | .write a v nx => .write (sh A D a) v (ext r' nx)
    | .sample m hm nx => .sample m hm (fun i => ext r' (nx i))
    | .query x nx => .query x (fun v => ext r' (nx v))
    | .halt => .halt
def outF (A D : ℕ) (r' : Regs w K') (mem' : Mem w) :
    Option (Regs w K × Mem w × Trace) → Option (Regs w K' × Mem w × Trace) :=
  Option.map fun x => (ext r' x.1, mg A D mem' x.2.1, shT A D x.2.2)
theorem run_wrapM (A D : ℕ) (M : Machine w K) (O : Oracle w) :
    ∀ fuel (r' : Regs w K') (mem' : Mem w),
      (wrapM hK A D M).run O fuel r' mem' =
        (M.run O fuel (rd hK r') (mem' ∘ sh A D)).map (outF A D r' mem') := by
  intro fuel
  induction fuel with
  | zero => intro r' mem'; rw [Machine.run, Machine.run, PMF.pure_map]; rfl
  | succ f ih =>
    intro r' mem'
    have hs : (wrapM hK A D M).step r' = match M.step (rd hK r') with
      | .read a nx => .read (sh A D a) (fun v => ext r' (nx v))
      | .write a v nx => .write (sh A D a) v (ext r' nx)
      | .sample m hm nx => .sample m hm (fun i => ext r' (nx i))
      | .query x nx => .query x (fun v => ext r' (nx v))
      | .halt => .halt := rfl
    cases h : M.step (rd hK r') with
    | halt =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]
      rw [PMF.pure_map]
      simp only [outF, Option.map_some, ext_rd hK, mg_self]
      rfl
    | read a nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]
      simp only [ih, rd_ext, PMF.map_comp, Function.comp_apply]
      congr 1; funext x
      rcases x with _ | ⟨r, m, t⟩
      · rfl
      · simp [outF, ext_ext, shT]
    | write a v nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]
      simp only [ih, rd_ext, PMF.map_comp, update_comp_sh]
      congr 1; funext x
      rcases x with _ | ⟨r, m, t⟩
      · rfl
      · simp [outF, ext_ext, shT, mg_update]
    | sample m hm nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]
      simp only [ih, rd_ext, PMF.map_bind]
      congr 1; funext i
      congr 1; funext x
      rcases x with _ | ⟨r, m, t⟩
      · rfl
      · simp [outF, ext_ext]
    | query x nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]
      simp only [ih, rd_ext]
      congr 1; funext x
      rcases x with _ | ⟨r, m, t⟩
      · rfl
      · simp [outF, ext_ext]
theorem queriesWithin_wrapM (A D : ℕ) (M : Machine w K) (τ b c : ℕ)
    (h : QueriesWithin M τ b c) : QueriesWithin (wrapM hK A D M) τ b c := by
  intro r' x nx hq
  have hs : (wrapM hK A D M).step r' = match M.step (rd hK r') with
    | .read a nx => .read (sh A D a) (fun v => ext r' (nx v))
    | .write a v nx => .write (sh A D a) v (ext r' nx)
    | .sample m hm nx => .sample m hm (fun i => ext r' (nx i))
    | .query x nx => .query x (fun v => ext r' (nx v))
    | .halt => .halt := rfl
  cases hM : M.step (rd hK r') with
  | query y ny =>
    rw [hM] at hs; rw [hs] at hq
    cases hq
    exact h _ _ _ hM
  | halt => rw [hM] at hs; rw [hs] at hq; cases hq
  | read a ny => rw [hM] at hs; rw [hs] at hq; cases hq
  | write a v ny => rw [hM] at hs; rw [hs] at hq; cases hq
  | sample m hm ny => rw [hM] at hs; rw [hs] at hq; cases hq
end CombX.Wrap
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K N : ℕ}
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
end Machine
end OblivRAMLib
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K : ℕ}
namespace DetExec
variable {M : Machine w K} {O : Oracle w}
theorem run_eq {r m r' m' t k} (h : DetExec M O r m r' m' t k) (hh : M.step r' = .halt) :
    ∀ f, k < f → M.run O f r m = PMF.pure (some (r', m', t)) := by
  induction h with
  | refl r m =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    exact Machine.run_succ_halt M O g _ _ hh
  | read hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_read M O g _ _ hs, ih hh g (by omega), PMF.pure_map]; rfl
  | write hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_write M O g _ _ hs, ih hh g (by omega), PMF.pure_map]; rfl
  | skip hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_skip M O g _ _ hs, ih hh g (by omega)]
  | query hs _ ih =>
    intro f hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [Machine.run_succ_query M O g _ _ hs, ih hh g (by omega)]
theorem iter (s : ℕ → Regs w K) (mm : ℕ → Mem w) (τ : ℕ → Trace) (c : ℕ) :
    ∀ n, (∀ j < n, DetExec M O (s j) (mm j) (s (j + 1)) (mm (j + 1)) (τ j) c) →
      DetExec M O (s 0) (mm 0) (s n) (mm n) ((List.range n).flatMap τ) (n * c) := by
  intro n
  induction n with
  | zero => intro _; simpa using DetExec.refl (M := M) (O := O) (s 0) (mm 0)
  | succ n ih =>
    intro h
    have := (ih fun j hj => h j (by omega)).trans (h n (by omega))
    refine this.cast ?_ ?_
    · simp [List.range_succ, List.flatMap_append]
    · ring
end DetExec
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
theorem cnt_ext (r : Regs w 990) (x : Regs w 960) : cnt (ext r x) = cnt r := by
  unfold cnt; simp only [ext, iHi, iLo]; rfl
theorem callM_step (P : Regs w 990 → Option (CallS w)) (ctl : Regs w 990 → Op w 990)
    (r : Regs w 990) (c : CallS w) (h : P r = some c) : (callM P ctl).step r = callOp c r := by
  simp [callM, h]
theorem callM_step_ctl (P : Regs w 990 → Option (CallS w)) (ctl : Regs w 990 → Op w 990)
    (r : Regs w 990) (h : P r = none) : (callM P ctl).step r = ctl r := by
  simp [callM, h]
end CombX.Call
end
section
set_option autoImplicit false
namespace CombX.Ctl
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call
variable {w : ℕ}
def Succ (op : Op w 990) (s : Regs w 990) : Prop :=
  match op with
  | .read _ nx => ∃ v, s = nx v
  | .write _ _ nx => s = nx
  | .sample _ _ nx => ∃ i, s = nx i
  | .query _ nx => ∃ v, s = nx v
  | .halt => False
structure GuardOK (P : Regs w 990 → Option (CallS w)) (D : Regs w 990 → Bool)
    (Cm : Regs w 990 → ℕ) (Sm : ℕ) (ctl0 : Regs w 990 → Op w 990) : Prop where
  ctlDep : CtlDep P
  dSet : ∀ s k, D (setCnt s k) = D s
  cmSet : ∀ s k, Cm (setCnt s k) = Cm s
  cmBound : ∀ r, Cm r < 2 ^ w * 2 ^ w
  haltD : ∀ r, ctl0 r = .halt → D r = true
  doneHalt : ∀ r, D r = true → P r = none ∧ ctl0 r = .halt
  ctlCm : ∀ r, P r = none → D r = false → ∀ s, Succ (ctl0 r) s → D s = true ∨ Cm s = Cm r
  call : ∀ r c, P r = some c → D r = false ∧ c.C ≤ Cm r ∧ c.base + c.Sp ≤ Sm ∧
    (∀ x : Regs w 960, Cm (ext r x) = Cm r ∧ D (ext r x) = false) ∧
    D (c.ret r) = false ∧ cnt (c.ret r) = cnt r ∧ Cm (c.ret r) = Cm r
section cost
variable {P : Regs w 990 → Option (CallS w)} {D : Regs w 990 → Bool} {Cm : Regs w 990 → ℕ}
  {Sm : ℕ} {ctl0 : Regs w 990 → Op w 990} (hG : GuardOK P D Cm Sm ctl0) (O : Oracle w)
include hG
theorem run_done (f : ℕ) (s : Regs w 990) (mem : Mem w) (hs : D s = true) (r' : Regs w 990)
    (m' : Mem w) (t : Trace) (h : some (r', m', t) ∈ ((gM P D Cm Sm ctl0).run O f s mem).support) :
    r' = s ∧ t = [] := by
  obtain ⟨hp, hc⟩ := hG.doneHalt s hs
  have hst : (gM P D Cm Sm ctl0).step s = .halt := by
    simp only [gM]; rw [callM_step_ctl _ _ _ hp, hc]; rfl
  cases f with
  | zero => simp [Machine.run] at h
  | succ f =>
    rw [run_succ_halt _ O f s mem hst] at h
    simp at h; exact ⟨h.1, h.2.2⟩
theorem fixS_cases (s : Regs w 990) (k : ℕ) (hk : k < 2 ^ w * 2 ^ w) :
    (D s = true ∧ D (fixS D s k) = true ∧ cnt (fixS D s k) = 0) ∨
    (D s = false ∧ D (fixS D s k) = false ∧ cnt (fixS D s k) = k ∧ Cm (fixS D s k) = Cm s) := by
  unfold fixS
  cases hd : D s
  · right
    rw [if_neg (by simp)]
    exact ⟨rfl, by rw [hG.dSet, hd], cnt_setCnt _ _ hk, hG.cmSet _ _⟩
  · left
    rw [if_pos rfl]
    exact ⟨rfl, by rw [hG.dSet, hd],
      cnt_setCnt _ _ (Nat.mul_pos (Nat.two_pow_pos w) (Nat.two_pow_pos w))⟩
theorem cost_guard :
    ∀ (f : ℕ) (r : Regs w 990) (mem : Mem w) (r' : Regs w 990) (m' : Mem w) (t : Trace),
      some (r', m', t) ∈ ((gM P D Cm Sm ctl0).run O f r mem).support →
      D r = false → cnt r ≤ Cm r →
      cnt r + t.length ≤ Cm r ∧ (∀ e ∈ t, e.2 < Sm) ∧ D r' = true ∧ cnt r' = 0 := by
  intro f
  induction f with
  | zero => intro r mem r' m' t h; simp [Machine.run] at h
  | succ f ih =>
    intro r mem r' m' t h hD hc
    cases hP : P r with
    | some c =>
      have hst : (gM P D Cm Sm ctl0).step r = callOp c r := by
        simp only [gM]; exact callM_step _ _ _ c hP
      obtain ⟨-, hcC, hSp, hext, hrD, hrc, hrC⟩ := hG.call r c hP
      have hPx : ∀ x k, P (setCnt (ext r x) k) = some c := fun x k =>
        (hG.ctlDep _ _ (hiEq_trans (hiEq_setCnt _ _) (hiEq_ext _ _))).trans hP
      cases hs : c.M.step (rd h960 r) with
      | halt =>
        have hop : callOp c r = .sample 1 Nat.one_pos (fun _ => c.ret r) := by
          simp only [callOp, hs]
        rw [run_succ_skip _ O f r mem (hst.trans hop)] at h
        have := ih _ _ _ _ _ h hrD (by rw [hrc, hrC]; exact hc)
        rw [hrc, hrC] at this; exact this
      | read a nx =>
        by_cases hg : a < c.Sp ∧ cnt r < c.C
        · have hop : callOp c r =
              .read (c.base + a) (fun v => setCnt (ext r (nx v)) (cnt r + 1)) := by
            simp only [callOp, hs, if_pos hg]
          rw [run_succ_read _ O f r mem (hst.trans hop)] at h
          simp only [PMF.support_map, Set.mem_image] at h
          obtain ⟨x, hx, hx'⟩ := h
          rcases x with _ | ⟨r1, m1, t1⟩
          · simp at hx'
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
          obtain ⟨rfl, rfl, rfl⟩ := hx'
          have hk : cnt r + 1 < 2 ^ w * 2 ^ w := by have := hG.cmBound r; omega
          have hc1 := cnt_setCnt (ext r (nx (mem (c.base + a)))) _ hk
          have hC1 : Cm (setCnt (ext r (nx (mem (c.base + a)))) (cnt r + 1)) = Cm r := by
            rw [hG.cmSet]; exact (hext _).1
          have hD1 := (hG.call _ c (hPx (nx (mem (c.base + a))) (cnt r + 1))).1
          have := ih _ _ _ _ _ hx hD1 (by rw [hc1, hC1]; omega)
          rw [hc1, hC1] at this
          refine ⟨by simp; omega, fun e he => ?_, this.2.2⟩
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · simp; omega
          · exact this.2.1 e he
        · have hop : callOp c r = stuck r := by simp only [callOp, hs, if_neg hg]
          rw [run_succ_skip _ O f r mem (hst.trans hop)] at h
          exact ih _ _ _ _ _ h hD hc
      | write a v nx =>
        by_cases hg : a < c.Sp ∧ cnt r < c.C
        · have hop : callOp c r = .write (c.base + a) v (setCnt (ext r nx) (cnt r + 1)) := by
            simp only [callOp, hs, if_pos hg]
          rw [run_succ_write _ O f r mem (hst.trans hop)] at h
          simp only [PMF.support_map, Set.mem_image] at h
          obtain ⟨x, hx, hx'⟩ := h
          rcases x with _ | ⟨r1, m1, t1⟩
          · simp at hx'
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
          obtain ⟨rfl, rfl, rfl⟩ := hx'
          have hk : cnt r + 1 < 2 ^ w * 2 ^ w := by have := hG.cmBound r; omega
          have hc1 := cnt_setCnt (ext r nx) _ hk
          have hC1 : Cm (setCnt (ext r nx) (cnt r + 1)) = Cm r := by
            rw [hG.cmSet]; exact (hext _).1
          have hD1 := (hG.call _ c (hPx nx (cnt r + 1))).1
          have := ih _ _ _ _ _ hx hD1 (by rw [hc1, hC1]; omega)
          rw [hc1, hC1] at this
          refine ⟨by simp; omega, fun e he => ?_, this.2.2⟩
          simp only [List.mem_cons] at he
          rcases he with rfl | he
          · simp; omega
          · exact this.2.1 e he
        · have hop : callOp c r = stuck r := by simp only [callOp, hs, if_neg hg]
          rw [run_succ_skip _ O f r mem (hst.trans hop)] at h
          exact ih _ _ _ _ _ h hD hc
      | sample k hk nx =>
        have hop : callOp c r = .sample k hk (fun i => ext r (nx i)) := by simp only [callOp, hs]
        rw [run_succ_sample _ O f r mem (hst.trans hop)] at h
        simp only [PMF.mem_support_bind_iff] at h
        obtain ⟨i, -, hi⟩ := h
        have := ih _ _ _ _ _ hi (hext _).2 (by rw [cnt_ext, (hext _).1]; exact hc)
        rw [cnt_ext, (hext _).1] at this; exact this
      | query x nx =>
        have hop : callOp c r = .query x (fun v => ext r (nx v)) := by simp only [callOp, hs]
        rw [run_succ_query _ O f r mem (hst.trans hop)] at h
        have := ih _ _ _ _ _ h (hext _).2 (by rw [cnt_ext, (hext _).1]; exact hc)
        rw [cnt_ext, (hext _).1] at this; exact this
    | none =>
      have hst : (gM P D Cm Sm ctl0).step r = guardOp D Cm Sm r (ctl0 r) := by
        simp only [gM]; exact callM_step_ctl _ _ _ hP
      have hsucc := hG.ctlCm r hP hD
      cases hs : ctl0 r with
      | halt => have := hG.haltD r hs; rw [hD] at this; cases this
      | read a nx =>
        rw [hs] at hsucc
        by_cases hg : a < Sm ∧ cnt r < Cm r
        · have hop : guardOp D Cm Sm r (ctl0 r) =
              .read a (fun v => fixS D (nx v) (cnt r + 1)) := by
            simp only [hs, guardOp, if_pos hg]
          rw [run_succ_read _ O f r mem (hst.trans hop)] at h
          simp only [PMF.support_map, Set.mem_image] at h
          obtain ⟨x, hx, hx'⟩ := h
          rcases x with _ | ⟨r1, m1, t1⟩
          · simp at hx'
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
          obtain ⟨rfl, rfl, rfl⟩ := hx'
          have hk : cnt r + 1 < 2 ^ w * 2 ^ w := by have := hG.cmBound r; omega
          rcases fixS_cases hG (nx (mem a)) (cnt r + 1) hk with ⟨-, hd1, hc1⟩ | ⟨hd0, hd1, hc1, hC1⟩
          · obtain ⟨rfl, rfl⟩ := run_done hG O _ _ _ hd1 _ _ _ hx
            refine ⟨by simp; omega, fun e he => ?_, hd1, hc1⟩
            simp at he; rw [he]; exact hg.1
          · have hCm : Cm (nx (mem a)) = Cm r := by
              rcases hsucc _ ⟨_, rfl⟩ with h' | h'
              · rw [hd0] at h'; cases h'
              · exact h'
            have := ih _ _ _ _ _ hx hd1 (by rw [hc1, hC1, hCm]; omega)
            rw [hc1, hC1, hCm] at this
            refine ⟨by simp; omega, fun e he => ?_, this.2.2⟩
            simp only [List.mem_cons] at he
            rcases he with rfl | he
            · exact hg.1
            · exact this.2.1 e he
        · have hop : guardOp D Cm Sm r (ctl0 r) = stuck r := by simp only [hs, guardOp, if_neg hg]
          rw [run_succ_skip _ O f r mem (hst.trans hop)] at h
          exact ih _ _ _ _ _ h hD hc
      | write a v nx =>
        rw [hs] at hsucc
        by_cases hg : a < Sm ∧ cnt r < Cm r
        · have hop : guardOp D Cm Sm r (ctl0 r) = .write a v (fixS D nx (cnt r + 1)) := by
            simp only [hs, guardOp, if_pos hg]
          rw [run_succ_write _ O f r mem (hst.trans hop)] at h
          simp only [PMF.support_map, Set.mem_image] at h
          obtain ⟨x, hx, hx'⟩ := h
          rcases x with _ | ⟨r1, m1, t1⟩
          · simp at hx'
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
          obtain ⟨rfl, rfl, rfl⟩ := hx'
          have hk : cnt r + 1 < 2 ^ w * 2 ^ w := by have := hG.cmBound r; omega
          rcases fixS_cases hG nx (cnt r + 1) hk with ⟨-, hd1, hc1⟩ | ⟨hd0, hd1, hc1, hC1⟩
          · obtain ⟨rfl, rfl⟩ := run_done hG O _ _ _ hd1 _ _ _ hx
            refine ⟨by simp; omega, fun e he => ?_, hd1, hc1⟩
            simp at he; rw [he]; exact hg.1
          · have hCm : Cm nx = Cm r := by
              rcases hsucc _ rfl with h' | h'
              · rw [hd0] at h'; cases h'
              · exact h'
            have := ih _ _ _ _ _ hx hd1 (by rw [hc1, hC1, hCm]; omega)
            rw [hc1, hC1, hCm] at this
            refine ⟨by simp; omega, fun e he => ?_, this.2.2⟩
            simp only [List.mem_cons] at he
            rcases he with rfl | he
            · exact hg.1
            · exact this.2.1 e he
        · have hop : guardOp D Cm Sm r (ctl0 r) = stuck r := by simp only [hs, guardOp, if_neg hg]
          rw [run_succ_skip _ O f r mem (hst.trans hop)] at h
          exact ih _ _ _ _ _ h hD hc
      | sample k hk nx =>
        rw [hs] at hsucc
        have hop : guardOp D Cm Sm r (ctl0 r) = .sample k hk (fun i => fixS D (nx i) (cnt r)) := by
          simp only [hs, guardOp]
        rw [run_succ_sample _ O f r mem (hst.trans hop)] at h
        simp only [PMF.mem_support_bind_iff] at h
        obtain ⟨i, -, hx⟩ := h
        have hk' : cnt r < 2 ^ w * 2 ^ w := cnt_lt r
        rcases fixS_cases hG (nx i) (cnt r) hk' with ⟨-, hd1, hc1⟩ | ⟨hd0, hd1, hc1, hC1⟩
        · obtain ⟨rfl, rfl⟩ := run_done hG O _ _ _ hd1 _ _ _ hx
          exact ⟨by simpa using hc, by simp, hd1, hc1⟩
        · have hCm : Cm (nx i) = Cm r := by
            rcases hsucc _ ⟨i, rfl⟩ with h' | h'
            · rw [hd0] at h'; cases h'
            · exact h'
          have := ih _ _ _ _ _ hx hd1 (by rw [hc1, hC1, hCm]; omega)
          rw [hc1, hC1, hCm] at this; exact this
      | query x nx =>
        rw [hs] at hsucc
        have hop : guardOp D Cm Sm r (ctl0 r) = .query x (fun v => fixS D (nx v) (cnt r)) := by
          simp only [hs, guardOp]
        rw [run_succ_query _ O f r mem (hst.trans hop)] at h
        have hk' : cnt r < 2 ^ w * 2 ^ w := cnt_lt r
        rcases fixS_cases hG (nx (O x)) (cnt r) hk' with ⟨-, hd1, hc1⟩ | ⟨hd0, hd1, hc1, hC1⟩
        · obtain ⟨rfl, rfl⟩ := run_done hG O _ _ _ hd1 _ _ _ h
          exact ⟨by simpa using hc, by simp, hd1, hc1⟩
        · have hCm : Cm (nx (O x)) = Cm r := by
            rcases hsucc _ ⟨_, rfl⟩ with h' | h'
            · rw [hd0] at h'; cases h'
            · exact h'
          have := ih _ _ _ _ _ h hd1 (by rw [hc1, hC1, hCm]; omega)
          rw [hc1, hC1, hCm] at this; exact this
end cost
end CombX.Ctl
namespace CombX.Ctl
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call
variable {w : ℕ}
theorem setCnt_lo (r : Regs w 990) (k : ℕ) (i : Fin (990 + 3)) (hi : i.val < 963 ∨ 965 ≤ i.val) :
    setCnt r k i = r i := by
  unfold setCnt
  have h1 : i ≠ iLo := by intro e; subst e; simp [iLo] at hi
  have h2 : i ≠ iHi := by intro e; subst e; simp [iHi] at hi
  rw [Function.update_of_ne h2, Function.update_of_ne h1]
end CombX.Ctl
end
section
namespace OblivRAMLib
open OblivRAM OptBins
open OblivCircuit (uprob)
theorem outer_le_one {β : Type*} (p : PMF β) (s : Set β) : p.toOuterMeasure s ≤ 1 := by
  calc p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := (p.toOuterMeasure).mono (Set.subset_univ _)
    _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]
end OblivRAMLib
end
section
namespace OblivRAMLib.TwoChoice
open OblivRAM OblivHT OblivRAMLib.ScanHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
section hybrid
variable (M : Machine w K) (fuel j : ℕ) (tb te : Trace) (LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace)
  (a : OblivHT.Adversary w n)
noncomputable def nx (h : LHist w) (x : Fin (2 ^ j) × Fin (2 ^ j)) : LHist w :=
  h ++ [(idealAnswer a.input (a.next h), LT x)]
variable {M fuel j tb te LT a}
variable {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop}
end hybrid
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
namespace OblivRAMLib2.SecX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecXComb
variable {w n K : ℕ}
theorem fin0_eq {β : Type*} (f g : Fin 0 → β) : f = g := funext fun i => i.elim0
variable {M : Machine w K} {fuel j m₁ : ℕ} {H : Oracle w → Word w → Fin (2 ^ j) × Fin (2 ^ j)}
  {tb te : Trace} {LT : Fin (2 ^ j) × Fin (2 ^ j) → Trace}
  {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
  {Good : Oracle w → (Fin n → Elem w) → Prop} {St : Oracle w → (Fin n → Elem w) → Finset (Fin n)}
end OblivRAMLib2.SecX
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
namespace SmallX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib2.SecX OblivRAMLib2.SecXComb
variable {w n K : ℕ}
theorem mem_placedSet {m : ℕ} (s : Fin m → Option (Fin n)) (i : Fin n) :
    i ∈ placedSet s ↔ Placed s i := by
  classical
  unfold placedSet; simp
theorem unv_none (I : Fin n → Elem w) (Q : List (Option (Word w))) :
    unvisited (unvisited I Q) [none] = unvisited I Q := by
  classical
  funext i; unfold unvisited
  rcases h : I i with _ | ⟨k, v⟩
  · simp
  · simp only; split_ifs <;> simp_all
end SmallX
end
section
namespace OblivRAMLib2.ScanHT2
open OblivRAM OblivHT OblivRAMLib
variable {w : ℕ}
def two (w : ℕ) : Word w := Word.ofNat w 2
def finL (r : Rg w) : Rg w :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update r 0 (if r iF = one w then one w else Word.zero w)) 1 (r iA)) 2 (two w))
    iP (Word.zero w)) iI (Word.zero w)) iF (Word.zero w)
def scanHT (w n : ℕ) : Machine w 960 where
  step r :=
    if r 2 = two w then .halt
    else if r 0 = one w then
      if (r iP).val = 0 then
        if (r iI).val < n then .read (3 * (r iI).val) (rd r iV0 1)
        else .sample 1 Nat.one_pos (fun _ => finL r)
      else if (r iP).val = 1 then .read (3 * (r iI).val + 1) (rd r iV1 2)
      else if (r iP).val = 2 then .read (3 * (r iI).val + 2) (rd r iV2 3)
      else .write (3 * (r iI).val) (if mt r then Word.zero w else r iV0) (afterW r)
    else .sample 1 Nat.one_pos (fun _ => Function.update r 2 (two w))
def elemTrace (i : ℕ) : Trace := [(false, 3 * i), (false, 3 * i + 1), (false, 3 * i + 2), (true, 3 * i)]
def scanTr (n : ℕ) : Trace := (List.range n).flatMap elemTrace
theorem scanTr_length (n : ℕ) : (scanTr n).length = 4 * n := by
  unfold scanTr
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.flatMap_append, elemTrace] at ih ⊢; omega
theorem ofNat_val {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := Nat.mod_eq_of_lt h
theorem ofNat_ne {a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w) (h : a ≠ b) :
    Word.ofNat w a ≠ Word.ofNat w b := by
  intro h'; apply h; have := congrArg Fin.val h'; rwa [ofNat_val ha, ofNat_val hb] at this
theorem zero_eq_ofNat : Word.zero w = Word.ofNat w 0 := by ext; simp [Word.ofNat, Word.zero]
section words
variable (hw : 2 ≤ w)
include hw
theorem lt_pow {a : ℕ} (ha : a < 4) : a < 2 ^ w :=
  lt_of_lt_of_le ha (by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw)
theorem one_ne_zero' : one w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem two_ne_zero' : two w ≠ Word.zero w := by
  rw [zero_eq_ofNat]; exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem two_ne_one : two w ≠ one w :=
  ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem lookupCmd_2_ne_two (kq : Option (Word w)) : lookupCmd kq 2 ≠ two w := by
  cases kq with
  | none => simp only [lookupCmd]; exact fun h => two_ne_zero' hw (by simpa using h.symm)
  | some k => simp only [lookupCmd]; exact fun h => two_ne_one hw (by simpa [one] using h.symm)
theorem lookupCmd_0 (kq : Option (Word w)) : lookupCmd kq 0 = one w := by
  cases kq <;> simp [lookupCmd, one]
theorem mt_iff (kq : Option (Word w)) (u x : Elem w) (hux : u = none ∨ u = x) :
    (encElem u 0 = one w ∧ encElem x 1 = lookupCmd kq 1 ∧ lookupCmd kq 2 = one w) ↔
      ∃ k v, kq = some k ∧ u = some (k, v) := by
  cases kq with
  | none =>
    simp only [lookupCmd, reduceCtorEq, false_and, exists_const, iff_false, not_and]
    intro _ _ h; exact one_ne_zero' hw (by simpa using h.symm)
  | some k =>
    rcases hux with rfl | rfl
    · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
      intro h; exact absurd h.symm (one_ne_zero' hw)
    · rcases u with _ | ⟨k', v'⟩
      · simp only [encElem, reduceCtorEq, and_false, exists_const, iff_false, not_and]
        intro h; exact absurd h.symm (one_ne_zero' hw)
      · simp [encElem, lookupCmd, one]
end words
def Mt {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) (i : Fin n) : Prop :=
  ∃ k v, kq = some k ∧ U i = some (k, v)
noncomputable def U' {n : ℕ} (kq : Option (Word w)) (U : Fin n → Elem w) : Fin n → Elem w := by
  classical exact fun i => if Mt kq U i then none else U i
def MemInv {n : ℕ} (X U : Fin n → Elem w) (m : Mem w) : Prop :=
  ∀ i : Fin n, m (3 * i) = encElem (U i) 0 ∧ m (3 * i + 1) = encElem (X i) 1 ∧
    m (3 * i + 2) = encElem (X i) 2
def Sub {n : ℕ} (U X : Fin n → Elem w) : Prop := ∀ i, U i = none ∨ U i = X i
theorem low_ne {i : Fin (960 + 3)} (hi : i.val < 3) (j : Fin (960 + 3)) (hj : 3 ≤ j.val) : i ≠ j := by
  intro h; subst h; omega
@[simp] theorem rd_low (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) (x : Fin (960 + 3))
    (hx : x.val < 3) (hi : 3 ≤ i.val) : rd r i p v x = r x := by
  simp only [rd]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx i hi)]
@[simp] theorem afterW_low (r : Rg w) (x : Fin (960 + 3)) (hx : x.val < 3) : afterW r x = r x := by
  simp only [afterW]
  rw [Function.update_of_ne (low_ne hx iP (by simp [iP])), Function.update_of_ne (low_ne hx iI (by simp [iI])),
    Function.update_of_ne (low_ne hx iA (by simp [iA])), Function.update_of_ne (low_ne hx iF (by simp [iF]))]
section loop
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
  (X U : Fin n → Elem w)
include hw hn
theorem setIn_low' (i : Fin (960 + 3)) (hi : i.val < 3) :
    setIn r (lookupCmd kq) i = lookupCmd kq ⟨i, hi⟩ := by simp [setIn, hi]
theorem inv (hP : r iP = Word.zero w) (hI : r iI = Word.zero w) (hF : r iF = Word.zero w)
    (hm : MemInv X U m) (hs : Sub U X) :
    ∀ j ≤ n,
      (∀ i : Fin (960 + 3), i.val < 3 → (st (setIn r (lookupCmd kq), m) j).1 i = setIn r (lookupCmd kq) i) ∧
      (st (setIn r (lookupCmd kq), m) j).1 iP = Word.zero w ∧
      (st (setIn r (lookupCmd kq), m) j).1 iI = Word.ofNat w j ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ∨ (st (setIn r (lookupCmd kq), m) j).1 iF = Word.zero w) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w ↔ ∃ i : Fin n, i.val < j ∧ Mt kq U i) ∧
      ((st (setIn r (lookupCmd kq), m) j).1 iF = one w →
        ∃ i : Fin n, i.val < j ∧ ∃ k, kq = some k ∧ U i = some (k, (st (setIn r (lookupCmd kq), m) j).1 iA)) ∧
      (∀ i : Fin n, (st (setIn r (lookupCmd kq), m) j).2 (3 * i) =
        encElem (if i.val < j then U' kq U i else U i) 0) ∧
      (∀ a, a % 3 ≠ 0 → (st (setIn r (lookupCmd kq), m) j).2 a = m a) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hlow : ∀ x : Fin (960 + 3), 3 ≤ x.val → setIn r (lookupCmd kq) x = r x := by
      intro x hx; simp [setIn]; omega
    refine ⟨fun i _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩
    · show setIn r (lookupCmd kq) iP = _; rw [hlow iP (by simp [iP]), hP]
    · show setIn r (lookupCmd kq) iI = _; rw [hlow iI (by simp [iI]), hI, zero_eq_ofNat]
    · right; show setIn r (lookupCmd kq) iF = _; rw [hlow iF (by simp [iF]), hF]
    · show setIn r (lookupCmd kq) iF = _ ↔ _
      rw [hlow iF (by simp [iF]), hF]
      constructor
      · intro h; exact absurd h.symm (one_ne_zero' hw)
      · rintro ⟨_, h, _⟩; exact absurd h (Nat.not_lt_zero _)
    · show setIn r (lookupCmd kq) iF = _ → _
      rw [hlow iF (by simp [iF]), hF]; intro h; exact absurd h.symm (one_ne_zero' hw)
    · intro i; simp [st, (hm i).1]
  | succ j ih =>
    intro hj
    obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := ih (by omega)
    set p := st (setIn r (lookupCmd kq), m) j with hp
    rw [show st (setIn r (lookupCmd kq), m) (j + 1) = body p from rfl]
    have hjv : (p.1 iI).val = j := by rw [hI']; exact ofNat_val (by omega)
    have hjn : j < n := by omega
    set jj : Fin n := ⟨j, hjn⟩
    have e0 : p.2 (3 * j) = encElem (U jj) 0 := by
      have := hmf jj; simp only [jj, lt_irrefl, if_false] at this; exact this
    have e1 : p.2 (3 * j + 1) = encElem (X jj) 1 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.1
    have e2 : p.2 (3 * j + 2) = encElem (X jj) 2 := by
      rw [hmo _ (by omega)]; exact (hm jj).2.2
    set r3 := rd (rd (rd p.1 iV0 1 (p.2 (3 * j))) iV1 2 (p.2 (3 * j + 1))) iV2 3 (p.2 (3 * j + 2))
      with hr3
    have hbody : body p = (afterW r3, Function.update p.2 (3 * j)
        (if mt r3 then Word.zero w else r3 iV0)) := by
      simp only [body, hjv, hr3]
    rw [hbody]
    have r3V0 : r3 iV0 = encElem (U jj) 0 := by rw [← e0]; simp [hr3, rd, iV0, iV1, iV2, iP]
    have r3V1 : r3 iV1 = encElem (X jj) 1 := by rw [← e1]; simp [hr3, rd, iV1, iV2, iP]
    have r3V2 : r3 iV2 = encElem (X jj) 2 := by rw [← e2]; simp [hr3, rd, iV2, iP]
    have r31 : r3 1 = lookupCmd kq 1 := by
      rw [hr3, rd_low _ iV2 _ _ 1 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 1 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 1 (by decide) (by simp [iV0])]
      rw [h0 1 (by decide), setIn_low' hw hn kq r 1 (by decide)]; rfl
    have r32 : r3 2 = lookupCmd kq 2 := by
      rw [hr3, rd_low _ iV2 _ _ 2 (by decide) (by simp [iV2]), rd_low _ iV1 _ _ 2 (by decide) (by simp [iV1]),
        rd_low _ iV0 _ _ 2 (by decide) (by simp [iV0])]
      rw [h0 2 (by decide), setIn_low' hw hn kq r 2 (by decide)]; rfl
    have hmt : mt r3 ↔ Mt kq U jj := by
      unfold mt; rw [r3V0, r3V1, r31, r32]; exact mt_iff hw kq (U jj) (X jj) (hs jj)
    have r3F : r3 iF = p.1 iF := by simp [hr3, rd, iF, iV0, iV1, iV2, iP]
    have r3A : r3 iA = p.1 iA := by simp [hr3, rd, iA, iV0, iV1, iV2, iP]
    have r3I : r3 iI = p.1 iI := by simp [hr3, rd, iI, iV0, iV1, iV2, iP]
    have aF : afterW r3 iF = if mt r3 then one w else p.1 iF := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iF ≠ iP), Function.update_of_ne (by decide : iF ≠ iI),
        Function.update_of_ne (by decide : iF ≠ iA), Function.update_self, r3F]
    have aA : afterW r3 iA = if mt r3 then encElem (X jj) 2 else p.1 iA := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iA ≠ iP), Function.update_of_ne (by decide : iA ≠ iI),
        Function.update_self, r3A, r3V2]
    have aI : afterW r3 iI = Word.ofNat w (j + 1) := by
      simp only [afterW]
      rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_self, r3I, hjv]
    dsimp only
    refine ⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [afterW_low _ i hi, hr3, rd_low _ iV2 _ _ i hi (by simp [iV2]), rd_low _ iV1 _ _ i hi (by simp [iV1]),
        rd_low _ iV0 _ _ i hi (by simp [iV0]), h0 i hi]
    · simp [afterW]
    · exact aI
    · rw [aF]; split_ifs
      · left; rfl
      · exact hF01
    · rw [aF]
      by_cases hm3 : mt r3
      · rw [if_pos hm3]
        simp only [true_iff]; exact ⟨jj, by simp [jj], hmt.mp hm3⟩
      · rw [if_neg hm3, hFiff]
        constructor
        · rintro ⟨i, hi, hM⟩; exact ⟨i, by omega, hM⟩
        · rintro ⟨i, hi, hM⟩
          refine ⟨i, ?_, hM⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
          · exact hi
          · exfalso; apply hm3; apply hmt.mpr
            have : i = jj := Fin.ext hi
            rw [← this]; exact hM
    · rw [aF, aA]
      by_cases hm3 : mt r3
      · rw [if_pos hm3, if_pos hm3]; intro _
        obtain ⟨k, v, hk, hU⟩ := hmt.mp hm3
        refine ⟨jj, by simp [jj], k, hk, ?_⟩
        rcases hs jj with h | h
        · rw [h] at hU; cases hU
        · rw [hU] at h ⊢; rw [← h]; simp [encElem]
      · rw [if_neg hm3, if_neg hm3]; intro h
        obtain ⟨i, hi, hk⟩ := hFA h
        exact ⟨i, by omega, hk⟩
    · intro i
      by_cases hij : (i : ℕ) = j
      · have hi' : i = jj := Fin.ext hij
        rw [hij, Function.update_self, hi']
        simp only [jj, show j < j + 1 by omega, if_true, U']
        by_cases hM : Mt kq U jj
        · rw [if_pos (hmt.mpr hM), if_pos hM]; simp [encElem]
        · rw [if_neg (fun h => hM (hmt.mp h)), if_neg hM, r3V0]
      · rw [Function.update_of_ne (by omega), hmf i]
        have : (i : ℕ) < j ↔ (i : ℕ) < j + 1 := by omega
        simp only [this]
    · intro a ha
      rw [Function.update_of_ne (by omega), hmo a ha]
end loop
section steps
variable {n : ℕ} (r : Rg w)
theorem step_halt (h2 : r 2 = two w) : (scanHT w n).step r = .halt := by simp [scanHT, h2]
theorem step_other (h2 : r 2 ≠ two w) (h0 : r 0 ≠ one w) :
    (scanHT w n).step r = .sample 1 Nat.one_pos (fun _ => Function.update r 2 (two w)) := by
  simp [scanHT, h2, h0]
variable (h2 : r 2 ≠ two w) (h0 : r 0 = one w)
include h2 h0
theorem step_r0 (hP : (r iP).val = 0) (hlt : (r iI).val < n) :
    (scanHT w n).step r = .read (3 * (r iI).val) (rd r iV0 1) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_pos hP, if_pos hlt]
theorem step_fin (hP : (r iP).val = 0) (hlt : ¬ (r iI).val < n) :
    (scanHT w n).step r = .sample 1 Nat.one_pos (fun _ => finL r) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_pos hP, if_neg hlt]
theorem step_r1 (hP : (r iP).val = 1) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .read (3 * i + 1) (rd r iV1 2) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_neg (by omega), if_pos hP, hI]
theorem step_r2 (hP : (r iP).val = 2) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .read (3 * i + 2) (rd r iV2 3) := by
  simp only [scanHT]; rw [if_neg h2, if_pos h0, if_neg (by omega), if_neg (by omega), if_pos hP, hI]
theorem step_w (hP : (r iP).val = 3) (i : ℕ) (hI : (r iI).val = i) :
    (scanHT w n).step r = .write (3 * i) (if mt r then Word.zero w else r iV0) (afterW r) := by
  simp only [scanHT]
  rw [if_neg h2, if_pos h0, if_neg (by omega), if_neg (by omega), if_neg (by omega), hI]
end steps
@[simp] theorem rd_P (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) :
    rd r i p v iP = Word.ofNat w p := by simp [rd]
theorem rd_I (r : Rg w) (i : Fin (960 + 3)) (p : ℕ) (v : Word w) (hi : i ≠ iI) :
    rd r i p v iI = r iI := by
  simp only [rd]; rw [Function.update_of_ne (by decide : iI ≠ iP), Function.update_of_ne hi.symm]
section lookup
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn
theorem body_exec (O : Oracle w) (p : Rg w × Mem w) (j : ℕ) (hj : j < n)
    (h2 : p.1 2 ≠ two w) (h0 : p.1 0 = one w) (hP : p.1 iP = Word.zero w) (hI : (p.1 iI).val = j) :
    DetExec (scanHT w n) O p.1 p.2 (body p).1 (body p).2 (elemTrace j) 4 := by
  set i := (p.1 iI).val with hi
  set r1 := rd p.1 iV0 1 (p.2 (3 * i))
  set r2 := rd r1 iV1 2 (p.2 (3 * i + 1))
  set r3 := rd r2 iV2 3 (p.2 (3 * i + 2))
  have hPv : (p.1 iP).val = 0 := by rw [hP]; rfl
  have s1 := step_r0 p.1 h2 h0 (n := n) hPv (by omega)
  have l1 : ∀ x : Fin (960 + 3), x.val < 3 → r1 x = p.1 x := fun x hx => rd_low _ _ _ _ x hx (by simp [iV0])
  have l2 : ∀ x : Fin (960 + 3), x.val < 3 → r2 x = p.1 x := fun x hx =>
    (rd_low _ _ _ _ x hx (by simp [iV1])).trans (l1 x hx)
  have l3 : ∀ x : Fin (960 + 3), x.val < 3 → r3 x = p.1 x := fun x hx =>
    (rd_low _ _ _ _ x hx (by simp [iV2])).trans (l2 x hx)
  have I1 : (r1 iI).val = i := by simp only [r1]; rw [rd_I p.1 iV0 1 _ (by decide)]
  have I2 : (r2 iI).val = i := by simp only [r2]; rw [rd_I r1 iV1 2 _ (by decide), I1]
  have I3 : (r3 iI).val = i := by simp only [r3]; rw [rd_I r2 iV2 3 _ (by decide), I2]
  have s2 := step_r1 r1 (by rw [l1 2 (by decide)]; exact h2) (by rw [l1 0 (by decide)]; exact h0)
    (n := n) (by simp [r1, ofNat_val (lt_pow hw (show 1 < 4 by norm_num))]) i I1
  have s3 := step_r2 r2 (by rw [l2 2 (by decide)]; exact h2) (by rw [l2 0 (by decide)]; exact h0)
    (n := n) (by simp [r2, ofNat_val (lt_pow hw (show 2 < 4 by norm_num))]) i I2
  have s4 := step_w r3 (by rw [l3 2 (by decide)]; exact h2) (by rw [l3 0 (by decide)]; exact h0)
    (n := n) (by simp [r3, ofNat_val (lt_pow hw (show 3 < 4 by norm_num))]) i I3
  exact (DetExec.read s1 (DetExec.read s2 (DetExec.read s3 (DetExec.write s4 (DetExec.refl _ _))))).cast
    (by simp [elemTrace]; omega) rfl
theorem lookup_run (O : Oracle w) (kq : Option (Word w)) (r : Rg w) (m : Mem w)
    (X U : Fin n → Elem w) (hP : r iP = Word.zero w) (hI : r iI = Word.zero w)
    (hF : r iF = Word.zero w) (hm : MemInv X U m) (hs : Sub U X) :
    ∃ r' m', (scanHT w n).run O (4 * n + 2) (setIn r (lookupCmd kq)) m =
        PMF.pure (some (r', m', scanTr n)) ∧
      r' iP = Word.zero w ∧ r' iI = Word.zero w ∧ r' iF = Word.zero w ∧
      MemInv X (U' kq U) m' ∧
      (answer r' = none ↔ ¬ ∃ i, Mt kq U i) ∧
      (∀ a, answer r' = some a → ∃ i k, kq = some k ∧ U i = some (k, a)) := by
  have hinv := inv hw hn kq r m X U hP hI hF hm hs
  set rs := setIn r (lookupCmd kq)
  have hrs2 : rs 2 ≠ two w := by
    simp only [rs]; rw [setIn_low' hw hn kq r 2 (by decide)]; exact lookupCmd_2_ne_two hw kq
  have hrs0 : rs 0 = one w := by simp only [rs]; rw [setIn_low' hw hn kq r 0 (by decide)]; exact lookupCmd_0 hw kq
  have hloop := DetExec.iter (M := scanHT w n) (O := O) (fun j => (st (rs, m) j).1)
    (fun j => (st (rs, m) j).2) elemTrace 4 n (fun j hj => by
      obtain ⟨h0, hP', hI', -⟩ := hinv j hj.le
      exact body_exec hw hn O (st (rs, m) j) j hj (by rw [h0 2 (by decide)]; exact hrs2)
        (by rw [h0 0 (by decide)]; exact hrs0) hP' (by rw [hI']; exact ofNat_val (by omega)))
  obtain ⟨h0, hP', hI', hF01, hFiff, hFA, hmf, hmo⟩ := hinv n le_rfl
  set pn := st (rs, m) n
  have hfin := step_fin (n := n) pn.1 (by rw [h0 2 (by decide)]; exact hrs2)
    (by rw [h0 0 (by decide)]; exact hrs0) (by rw [hP']; rfl)
    (by rw [hI', ofNat_val hn]; exact lt_irrefl n)
  have hhalt : (scanHT w n).step (finL pn.1) = .halt := step_halt _ (by simp [finL, iP, iI, iF])
  have hex := (hloop.trans (DetExec.skip hfin (DetExec.refl _ _)))
  refine ⟨finL pn.1, pn.2, hex.run_eq hhalt _ (by omega) |>.trans (by simp [scanTr]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [finL, iP, iI, iF]
  · simp [finL, iP, iI, iF]
  · simp [finL, iP, iI, iF]
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · rw [hmf i, if_pos i.isLt]
    · rw [hmo _ (by omega)]; exact (hm i).2.1
    · rw [hmo _ (by omega)]; exact (hm i).2.2
  · have hans : answer (finL pn.1) = if pn.1 iF = one w then some (pn.1 iA) else none := by
      unfold answer
      have e0 : finL pn.1 0 = if pn.1 iF = one w then one w else Word.zero w := by
        simp [finL, iP, iI, iF]
      have e1 : finL pn.1 1 = pn.1 iA := by simp [finL, iP, iI, iF]
      rw [e0, e1]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd rfl h2
      · exact absurd h2.symm (one_ne_zero' hw)
      · rfl
    rw [hans]
    by_cases h : pn.1 iF = one w
    · rw [if_pos h]; simp only [reduceCtorEq, false_iff, not_not]
      obtain ⟨i, -, hi⟩ := hFiff.mp h; exact ⟨i, hi⟩
    · rw [if_neg h]; simp only [true_iff]
      rintro ⟨i, hi⟩; exact h (hFiff.mpr ⟨i, i.isLt, hi⟩)
  · intro a ha
    have e0 : finL pn.1 0 = if pn.1 iF = one w then one w else Word.zero w := by
      simp [finL, iP, iI, iF]
    have e1 : finL pn.1 1 = pn.1 iA := by simp [finL, iP, iI, iF]
    unfold answer at ha
    rw [e0, e1] at ha
    by_cases h : pn.1 iF = one w
    · rw [if_pos h] at ha
      have hone : one w = Word.ofNat w 1 := rfl
      rw [if_pos hone] at ha
      obtain ⟨i, -, k, hk, hU⟩ := hFA h
      exact ⟨i, k, hk, (Option.some.inj ha) ▸ hU⟩
    · rw [if_neg h, if_neg (fun h' => one_ne_zero' hw h'.symm)] at ha
      cases ha
end lookup
section func
variable {n : ℕ}
theorem unvisited_some (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) (k v : Word w) :
    unvisited I Q i = some (k, v) ↔ I i = some (k, v) ∧ some k ∉ Q := by
  classical
  unfold unvisited
  rcases h : I i with _ | ⟨k', v'⟩
  · simp
  · simp only
    split_ifs with hq
    · simp only [reduceCtorEq, false_iff, not_and, not_not, Option.some.injEq, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩; exact hq
    · simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, hq⟩
      · rintro ⟨⟨rfl, rfl⟩, -⟩; exact ⟨rfl, rfl⟩
theorem unvisited_none_or (I : Fin n → Elem w) (Q : List (Option (Word w))) (i : Fin n) :
    unvisited I Q i = none ∨ unvisited I Q i = I i := by
  classical
  unfold unvisited
  rcases I i with _ | ⟨k', v'⟩
  · simp
  · simp only; split_ifs <;> simp
theorem unvisited_nil (I : Fin n → Elem w) : unvisited I [] = I := by
  classical
  funext i; unfold unvisited; rcases I i with _ | ⟨k', v'⟩ <;> simp
end func
section exp
variable {n : ℕ} (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn
def RegInv (r : Rg w) : Prop := r iP = Word.zero w ∧ r iI = Word.zero w ∧ r iF = Word.zero w
theorem other_run (O : Oracle w) (r : Rg w) (m : Mem w) (h2 : r 2 ≠ two w) (h0 : r 0 ≠ one w) :
    (scanHT w n).run O (4 * n + 2) r m = PMF.pure (some (Function.update r 2 (two w), m, [])) :=
  (DetExec.skip (step_other r h2 h0) (DetExec.refl _ _)).run_eq
    (step_halt _ (by simp)) _ (by omega)
theorem build_run (O : Oracle w) (m : Mem w) :
    (scanHT w n).run O (4 * n + 2) (setIn (fun _ => Word.zero w) buildCmd) m =
      PMF.pure (some (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w), m, [])) := by
  apply other_run hw hn
  · simp only [setIn, buildCmd]; simp; exact (two_ne_zero' hw).symm
  · simp only [setIn, buildCmd]; simp; exact (one_ne_zero' hw).symm
theorem build_regInv : RegInv (Function.update (setIn (fun _ => Word.zero w) buildCmd) 2 (two w)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [setIn, iP, iI, iF]
theorem extract_run (O : Oracle w) (r : Rg w) (m : Mem w) :
    (scanHT w n).run O (4 * n + 2) (setIn r extractCmd) m =
      PMF.pure (some (Function.update (setIn r extractCmd) 2 (two w), m, [])) := by
  apply other_run hw hn
  · simp [setIn, extractCmd]; exact (two_ne_zero' hw).symm
  · simp [setIn, extractCmd, one]
    exact ofNat_ne (lt_pow hw (by norm_num)) (lt_pow hw (by norm_num)) (by norm_num)
theorem readArr_eq (X U : Fin n → Elem w) (m : Mem w) (hm : MemInv X U m) (hs : Sub U X) :
    readArr n m = U := by
  funext i
  have h0 : m (3 * i + ((0 : Fin 3) : ℕ)) = encElem (U i) 0 := by simpa using (hm i).1
  have h1 : m (3 * i + ((1 : Fin 3) : ℕ)) = encElem (X i) 1 := by simpa using (hm i).2.1
  have h2 : m (3 * i + ((2 : Fin 3) : ℕ)) = encElem (X i) 2 := by simpa using (hm i).2.2
  unfold readArr decElem
  dsimp only
  simp only [h0, h1, h2]
  have hz : Word.zero w ≠ Word.ofNat w 1 := fun h => one_ne_zero' hw h.symm
  rcases hs i with h | h
  · rw [h]; simp [encElem, hz]
  · rcases hU : U i with _ | ⟨k, v⟩
    · simp [encElem, hz]
    · rw [hU] at h; rw [← h]; simp [encElem]
theorem loadArr_inv (X : Fin n → Elem w) : MemInv X X (loadArr X) := by
  intro i
  have hi := i.isLt
  have key : ∀ j (hj : j < 3), loadArr X (3 * i + j) = encElem (X i) ⟨j, hj⟩ := by
    intro j hj
    simp only [loadArr]
    rw [dif_pos (by omega)]
    have e1 : (⟨(3 * i + j) / 3, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    have e2 : (⟨(3 * i + j) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = ⟨j, hj⟩ :=
      Fin.ext (by simp; omega)
    rw [e1, e2]
  exact ⟨key 0 (by norm_num), key 1 (by norm_num), key 2 (by norm_num)⟩
end exp
end OblivRAMLib2.ScanHT2
end
section
set_option autoImplicit false
namespace CombX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.SecX SmallX
variable {w n K : ℕ}
namespace Scan
open OblivRAMLib2.ScanHT2 (scanHT scanTr MemInv Sub RegInv Mt U')
def actS (γ : Equiv.Perm (Fin n)) : Equiv.Perm (Equiv.Perm (Fin n)) := Equiv.mulLeft γ⁻¹
def thS (mk : Fin n → Bool) (_z : Unit) : Fin n → Option (Fin n) :=
  fun p => if mk p then some p else none
def slotU (ℓ : Fin n → Option (Fin n)) (X : Fin n → Elem w) : Fin n → Elem w :=
  fun t => (ℓ t).bind X
def RepS (_O : Oracle w) (ℓ : Fin n → Option (Fin n)) (X : Fin n → Elem w) (r : Regs w 960)
    (m : Mem w) : Prop :=
  RegInv r ∧ (∃ X0 : Fin n → Elem w, MemInv X0 (slotU ℓ X) m ∧ Sub (slotU ℓ X) X0) ∧
    (∀ t t' i, ℓ t = some i → ℓ t' = some i → t = t') ∧
    (∀ i, (X i).isSome → ∃ t, ℓ t = some i) ∧ DistinctKeys X
theorem scanRep_zero (O : Oracle w) (ℓ : Fin n → Option (Fin n)) (X : Fin n → Elem w)
    (r : Regs w 960) (m : Mem w) (h : RepS O ℓ X r m) :
    RepS O ℓ X (fun _ => Word.zero w) m :=
  ⟨⟨rfl, rfl, rfl⟩, h.2⟩
theorem thS_ok : ThetaOK2 (n := n) (fun _ => PMF.pure ()) (thS (n := n)) := by
  intro mk _ z _
  refine ⟨?_, ?_, ?_⟩
  · intro p q t hp hq
    unfold thS at hp hq
    split_ifs at hp hq <;> simp only [Option.some.injEq] at hp hq
    exact hp.trans hq.symm
  · intro p t hp
    unfold thS at hp
    split_ifs at hp with h
    · simp only [Option.some.injEq] at hp; rw [← hp]; exact h
  · intro t ht
    exact ⟨t, by simp [thS, ht]⟩
theorem slotU_sub (ℓ : Fin n → Option (Fin n)) (X : Fin n → Elem w) (Q : List (Option (Word w)))
    (t : Fin n) : slotU ℓ (unvisited X Q) t = none ∨ slotU ℓ (unvisited X Q) t = slotU ℓ X t := by
  unfold slotU
  rcases ℓ t with _ | i
  · left; rfl
  · exact OblivRAMLib2.ScanHT2.unvisited_none_or X Q i
theorem slotU_U' (ℓ : Fin n → Option (Fin n)) (X : Fin n → Elem w) (kq : Option (Word w)) :
    U' kq (slotU ℓ X) = slotU ℓ (unvisited X [kq]) := by
  classical
  funext t
  unfold U' Mt slotU
  rcases hℓ : ℓ t with _ | i
  · simp
  · simp only [Option.bind_some]
    unfold unvisited
    rcases hX : X i with _ | ⟨k', v'⟩
    · simp
    · simp only [Option.some.injEq, Prod.mk.injEq, List.mem_singleton]
      by_cases hk : some k' = kq
      · rw [if_pos ⟨k', v', hk.symm, rfl, rfl⟩, if_pos hk]
      · rw [if_neg, if_neg hk]
        rintro ⟨k, v, hk2, rfl, rfl⟩; exact hk hk2.symm
theorem distinct_unv (X : Fin n → Elem w) (hX : DistinctKeys X) (Q : List (Option (Word w))) :
    DistinctKeys (unvisited X Q) := by
  intro i j k v v' hi hj
  rw [OblivRAMLib2.ScanHT2.unvisited_some] at hi hj
  exact hX i j k v v' hi.1 hj.1
theorem rep_step (O : Oracle w) (ℓ : Fin n → Option (Fin n)) (X : Fin n → Elem w) (r r' : Regs w 960)
    (m m' : Mem w) (kq : Option (Word w)) (h : RepS O ℓ X r m) (hr' : RegInv r')
    (X0 : Fin n → Elem w) (hX0 : Sub (slotU ℓ X) X0) (hm' : MemInv X0 (U' kq (slotU ℓ X)) m') :
    RepS O ℓ (unvisited X [kq]) r' m' := by
  obtain ⟨-, -, hinj, hcov, hd⟩ := h
  rw [slotU_U'] at hm'
  refine ⟨hr', ⟨X0, hm', fun t => ?_⟩, hinj, fun i hi => hcov i ?_, distinct_unv X hd _⟩
  · rcases slotU_sub ℓ X [kq] t with h | h
    · left; exact h
    · rw [h]; exact hX0 t
  · rcases OblivRAMLib2.ScanHT2.unvisited_none_or X [kq] i with h | h
    · rw [h] at hi; cases hi
    · rw [h] at hi; exact hi
theorem uniform_pair_fin0 :
    (PMF.uniformOfFintype (Equiv.Perm (Fin n) × Equiv.Perm (Fin 0))) =
      (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun π => (π, 1)) := by
  classical
  ext ⟨σ, τ⟩
  have hτ : τ = 1 := Subsingleton.elim _ _
  subst hτ
  rw [PMF.map_apply, PMF.uniformOfFintype_apply]
  rw [tsum_eq_single σ]
  · simp [PMF.uniformOfFintype_apply, Fintype.card_prod, Fintype.card_perm]
  · intro π hπ
    rw [if_neg]
    intro h; apply hπ; simp only [Prod.mk.injEq] at h; exact h.1.symm
variable (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn
end Scan
end CombX
end
section
set_option autoImplicit false
namespace CombX.Look
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl OblivRAMLib2.SecX SmallX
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
theorem setCnt_hi (r : Regs w 990) (k : ℕ) (i : Fin (990 + 3)) (hi : 965 ≤ i.val) :
    setCnt r k i = r i := hiEq_setCnt r k i hi
theorem setCnt_lo (r : Regs w 990) (k : ℕ) (i : Fin (990 + 3)) (hi : i.val < 963) :
    setCnt r k i = r i := by
  unfold setCnt
  rw [Function.update_of_ne, Function.update_of_ne]
  · intro e; subst e; simp [iLo] at hi
  · intro e; subst e; simp [iHi] at hi
theorem pcv_ext (r : Regs w 990) (x : Regs w 960) : pcv (ext r x) = pcv r := by
  unfold pcv; rw [ext_hi r x pcR (by simp [pcR])]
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
theorem dn_fin (hw : 16 ≤ w) (x : Regs w 990) : dn (fin x) = true := by
  simp only [dn, decide_eq_true_eq]
  constructor
  · exact pcv_setPc hw _ (by norm_num)
  · unfold fin setPc; rw [Function.update_of_ne (by decide), Function.update_self]
theorem dn_setCnt (x : Regs w 990) (k : ℕ) : dn (setCnt x k) = dn x := by
  simp only [dn, pcv_setCnt, setCnt_lo x k 2 (by decide)]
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
theorem aS_get (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ) :
    aS r0 pc q f k b c cn pcR = wd w pc ∧ aS r0 pc q f k b c cn iR = wd w q ∧
    aS r0 pc q f k b c cn tF = f ∧ aS r0 pc q f k b c cn tK = k ∧
    aS r0 pc q f k b c cn tB = b ∧ aS r0 pc q f k b c cn tC = c := by
  have hh : ∀ i : Fin (990 + 3), 965 ≤ i.val → aS r0 pc q f k b c cn i = setT r0 pc q f k b c i :=
    fun i hi => setCnt_hi _ _ i hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [hh _ (by simp [pcR, iR, tF, tK, tB, tC])]; simp [setT, pcR, iR, tF, tK, tB, tC])
theorem aS_pcv (hw : 16 ≤ w) (r0 : Regs w 990) (pc q : ℕ) (f k b c : Word w) (cn : ℕ)
    (hpc : pc < 65536) : pcv (aS r0 pc q f k b c cn) = pc := by
  unfold pcv; rw [(aS_get r0 pc q f k b c cn).1]; exact wd_val hw hpc
end CombX.RouteA
end
section
namespace PerfORAM.Circ
open OblivCircuit
variable {W : Type}
theorem renC_cost (c : Circuit W) (f : ℕ → ℕ) (hf : Function.Injective f) :
    (renC c f hf).cost = c.cost := by
  simp [renC, Circuit.cost, Function.comp_def, renGate]
theorem cmpC_cost (c : Circuit W) (m : ℕ) : (cmpC c m).cost = c.cost := renC_cost _ _ _
end PerfORAM.Circ
end
section
set_option autoImplicit false
namespace CombX.Place
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
theorem placeC_cost (c0 : Circuit (Word w)) (s n : ℕ) : (placeC c0 s n).cost = 2 * c0.cost := by
  unfold placeC; rw [cost_append, fillC_cost, cmpC_cost]; ring
end CombX.Place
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
theorem cost_append (c₁ c₂ : Circuit W) : Circuit.cost (c₁ ++ c₂) = c₁.cost + c₂.cost := by
  simp [Circuit.cost]
theorem cost_cons (g : Gate W) (c : Circuit W) : Circuit.cost (g :: c) = g.k + c.cost := by
  simp [Circuit.cost]
theorem cost_nil : Circuit.cost ([] : Circuit W) = 0 := rfl
theorem maxArity_append {c₁ c₂ : Circuit W} {K : ℕ} (h₁ : c₁.MaxArity K) (h₂ : c₂.MaxArity K) :
    Circuit.MaxArity (c₁ ++ c₂) K := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]
theorem maxSample_append {c₁ c₂ : Circuit W} {M : ℕ} (h₁ : c₁.MaxSample M)
    (h₂ : c₂.MaxSample M) : Circuit.MaxSample (c₁ ++ c₂) M := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]
theorem maxArity_cons {g : Gate W} {c : Circuit W} {K : ℕ} (hg : g.k ≤ K) (h : c.MaxArity K) :
    Circuit.MaxArity (g :: c) K := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']
theorem maxSample_cons {g : Gate W} {c : Circuit W} {M : ℕ} (hg : g.m ≤ M) (h : c.MaxSample M) :
    Circuit.MaxSample (g :: c) M := by
  intro g' hg'
  rcases List.mem_cons.1 hg' with rfl | h'
  exacts [hg, h g' h']
theorem maxSample_of_det {c : Circuit W} {M : ℕ} (hM : 1 ≤ M) (h : c.Deterministic) :
    c.MaxSample M := fun g hg => (h g hg).symm ▸ hM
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
theorem uprob_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uprob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold uprob
  congr
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def cnt {n : ℕ} (B : Fin n → Bool) : ℕ := (univ.filter fun i => B i = true).card
theorem cnt_comp_perm {n : ℕ} (m : Fin n → Bool) (τ : Equiv.Perm (Fin n)) :
    cnt (m ∘ τ) = cnt m := by
  unfold cnt
  refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact τ.injective h
  · intro b hb
    refine ⟨τ.symm b, ?_, by simp⟩
    simpa using hb
theorem uprob_comp_of_fiber {Ω : Type*} [Fintype Ω] {n : ℕ} {α : Type*}
    (Θ : Ω → Equiv.Perm (Fin n)) (K : ℕ) (hK0 : 0 < K)
    (hK : ∀ τ, (univ.filter fun ω => Θ ω = τ).card = K) (x y : Fin n → α) :
    uprob (fun ω => x ∘ Θ ω = y) = uprob (fun τ : Equiv.Perm (Fin n) => x ∘ τ = y) := by
  classical
  rw [uprob_eq, uprob_eq]
  have h1 : (univ.filter fun ω => x ∘ Θ ω = y).card =
      K * (univ.filter fun τ : Equiv.Perm (Fin n) => x ∘ τ = y).card := by
    rw [card_eq_sum_card_fiberwise (f := Θ) (t := univ.filter fun τ => x ∘ τ = y)
      (by intro ω hω; simpa using hω)]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun τ hτ => ?_
    rw [filter_filter, ← hK τ]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and] at hτ ⊢
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hτ, h⟩
  have h2 : Fintype.card Ω = K * Fintype.card (Equiv.Perm (Fin n)) := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := Θ) (t := univ) (by simp)]
    rw [mul_comm, ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun τ _ => ?_
    rw [← hK τ]
  rw [h1, h2]
  have hp : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK0
  push_cast
  field_simp
theorem fiber_card {n : ℕ} {P T : Type*} [Fintype P] [Fintype T] (m : Fin n → Bool)
    (β : P → Equiv.Perm (Fin n)) (hβinj : Function.Injective β) (hβm : ∀ p, m ∘ β p = m)
    (hβsurj : ∀ ρ : Equiv.Perm (Fin n), m ∘ ρ = m → ∃ p, β p = ρ)
    (A : T → Fin n → Bool) (σ : (Fin n → Bool) → Equiv.Perm (Fin n))
    (hσ : ∀ t, m ∘ σ (A t) = A t)
    (K : ℕ) (hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K)
    (τ : Equiv.Perm (Fin n)) :
    (univ.filter fun q : P × T => β q.1 * σ (A q.2) = τ).card = K := by
  classical
  rw [← hA (m ∘ τ) (cnt_comp_perm m τ)]
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq
    simp only [mem_filter, mem_univ, true_and] at hq ⊢
    funext i
    rw [← hq]
    simp only [Function.comp, Equiv.Perm.mul_apply]
    have h1 := congrFun (hβm q.1) (σ (A q.2) i)
    simp only [Function.comp] at h1
    rw [h1]
    exact (congrFun (hσ q.2) i).symm
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    have e₁ : β q₁.1 = τ * (σ (A q₁.2))⁻¹ := eq_mul_inv_of_mul_eq h₁
    have e₂ : β q₂.1 = τ * (σ (A q₂.2))⁻¹ := eq_mul_inv_of_mul_eq h₂
    rw [h] at e₁
    exact Prod.ext (hβinj (e₁.trans e₂.symm)) h
  · intro t ht
    simp only [mem_filter, mem_univ, true_and] at ht
    have hρ : m ∘ ⇑(τ * (σ (A t))⁻¹) = m := by
      funext i
      simp only [Function.comp, Equiv.Perm.mul_apply]
      have h1 := congrFun ht ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h1
      rw [← h1]
      have h2 := congrFun (hσ t) ((σ (A t))⁻¹ i)
      simp only [Function.comp] at h2
      rw [← h2]; simp
    obtain ⟨p, hp⟩ := hβsurj _ hρ
    refine ⟨(p, t), ?_, rfl⟩
    simp [hp]
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def wnat (w k : ℕ) : Word w := ⟨k % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩
theorem wnat_val {w k : ℕ} (h : k < 2 ^ w) : (wnat w k).val = k := Nat.mod_eq_of_lt h
def bitw (w : ℕ) (b : Bool) : Word w :=
  if b then ⟨1 % 2 ^ w, Nat.mod_lt _ (Nat.two_pow_pos w)⟩ else Word.zero w
theorem cnt_eq_sum {n : ℕ} (B : Fin n → Bool) : cnt B = ∑ i, if B i = true then 1 else 0 := by
  unfold cnt; rw [card_filter]
theorem cnt_cons {k : ℕ} (b : Bool) (B : Fin k → Bool) :
    cnt (Fin.cons b B : Fin (k + 1) → Bool) = (if b = true then 1 else 0) + cnt B := by
  rw [cnt_eq_sum, cnt_eq_sum, Fin.sum_univ_succ]
  simp
theorem cnt_le {n : ℕ} (B : Fin n → Bool) : cnt B ≤ n := by
  unfold cnt
  exact (card_filter_le _ _).trans (by simp)
theorem cnt_tail {k : ℕ} (B : Fin (k + 1) → Bool) :
    cnt B = (if B 0 = true then 1 else 0) + cnt (Fin.tail B) := by
  conv_lhs => rw [← Fin.cons_self_tail B]
  exact cnt_cons _ _
theorem two_inj {a b : ℕ} (h : a ≠ b) : Function.Injective (![a, b] : Fin 2 → ℕ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
def sampGate (w C a k : ℕ) (h : C ≠ a) : Gate (Word w) where
  k := 2
  addr := ![C, a]
  addr_inj := two_inj h
  m := k + 1
  m_pos := Nat.succ_pos k
  f := fun v ρ => ![wnat w ((v 0).val - if ρ.val < (v 0).val then 1 else 0),
    bitw w (decide (ρ.val < (v 0).val))]
def sampC (w C base : ℕ) : (k j : ℕ) → base + j + k ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => sampGate w C (base + j) k (by omega) :: sampC w C base k (j + 1) (by omega)
def samp (w C base : ℕ) : (k j : ℕ) → (h : base + j + k ≤ C) → (sampC w C base k j h).Tape →
    ℕ → Fin k → Bool
  | 0, _, _, _, _ => Fin.elim0
  | k + 1, j, h, t, r =>
      Fin.cons (decide (t.1.val < r))
        (samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r))
theorem sampC_cost (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [sampC, cost_cons, sampC_cost w C base k (j + 1)]
      simp only [sampGate]; ring
theorem sampC_arity (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxArity_cons (by simp [sampGate]) (sampC_arity w C base k (j + 1) _)
theorem sampC_sample (w C base : ℕ) : ∀ k j h, (sampC w C base k j h).MaxSample k
  | 0, _, _ => fun g hg => by simp [sampC] at hg
  | k + 1, j, h => maxSample_cons (by simp [sampGate])
      (fun g hg => (sampC_sample w C base k (j + 1) _ g hg).trans (Nat.le_succ k))
theorem cnt_samp (w C base : ℕ) : ∀ k j h t r, r ≤ k → cnt (samp w C base k j h t r) = r
  | 0, _, _, _, r, hr => by
      have : r = 0 := by omega
      subst this; unfold cnt; simp
  | k + 1, j, h, t, r, hr => by
      rw [samp, cnt_cons]
      by_cases hρ : t.1.val < r
      · simp only [hρ, decide_true, if_true]
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega
      · simp only [hρ, decide_false, if_false, Bool.false_eq_true]
        have : t.1.val < k + 1 := t.1.isLt
        rw [cnt_samp w C base k (j + 1) _ _ _ (by omega)]; omega
theorem card_fin_lt (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ρ.val < r).card = r := by
  have : (univ.filter fun ρ : Fin k => ρ.val < r) = (univ : Finset (Fin r)).map
      (Fin.castLEEmb hr) := by
    ext ρ
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨ρ.val, h⟩, rfl⟩
    · rintro ⟨i, rfl⟩; simp
  rw [this, card_map, card_univ, Fintype.card_fin]
theorem card_fin_ge (k r : ℕ) (hr : r ≤ k) :
    (univ.filter fun ρ : Fin k => ¬ ρ.val < r).card = k - r := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
    (fun ρ : Fin k => ρ.val < r)
  rw [card_fin_lt k r hr, card_univ, Fintype.card_fin] at h
  omega
theorem card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop)
    [DecidablePred P] :
    (univ.filter P).card = ∑ a, (univ.filter fun b => P (a, b)).card := by
  classical
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
  refine sum_congr rfl fun a _ => ?_
  refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
  · intro q hq; simp only [mem_filter, mem_univ, true_and] at hq ⊢; rw [← hq.2]; exact hq.1
  · intro q₁ h₁ q₂ h₂ h
    simp only [mem_filter, mem_univ, true_and] at h₁ h₂
    exact Prod.ext (h₁.2.trans h₂.2.symm) h
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨(a, b), by simp [hb], rfl⟩
theorem card_samp (w C base : ℕ) : ∀ k j h r (B : Fin k → Bool), cnt B = r →
    (univ.filter fun t => samp w C base k j h t r = B).card = r.factorial * (k - r).factorial
  | 0, j, h, r, B, hB => by
      have : r = 0 := by have := cnt_le B; omega
      subst this
      simp only [Nat.factorial_zero, Nat.sub_zero, mul_one]
      have hall : ∀ t, samp w C base 0 j h t 0 = B := fun t => funext fun i => i.elim0
      rw [Finset.filter_true_of_mem (fun t _ => hall t)]
      rfl
  | k + 1, j, h, r, B, hB => by
      classical
      have key : ∀ t : (sampC w C base (k + 1) j h).Tape,
          (samp w C base (k + 1) j h t r = B ↔
            decide (t.1.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
                Fin.tail B) := by
        intro t
        rw [samp]
        constructor
        · intro e; rw [← e]; exact ⟨rfl, rfl⟩
        · rintro ⟨e1, e2⟩; rw [e1, e2]; exact Fin.cons_self_tail B
      simp_rw [key]
      refine Eq.trans (card_filter_prod (α := Fin (k + 1))
        (β := (sampC w C base k (j + 1) (by omega)).Tape) (fun t =>
        decide (t.1.val < r) = B 0 ∧
          samp w C base k (j + 1) (by omega) t.2 (if t.1.val < r then r - 1 else r) =
            Fin.tail B)) ?_
      have hBt := cnt_tail B
      by_cases hb : B 0 = true
      · rw [if_pos hb] at hBt
        have hr : r ≤ k + 1 := by have := cnt_le B; omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ρ.val < r then (r - 1).factorial * (k - (r - 1)).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp only [hρ, decide_true, hb, true_and, if_true]
            exact card_samp w C base k (j + 1) _ (r - 1) (Fin.tail B) (by omega)
          · simp [hρ, hb]
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_lt _ _ hr, smul_eq_mul]
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [Nat.factorial_succ, show k + 1 - (r' + 1) = k - r' by omega]
        ring
      · have hb' : B 0 = false := by simpa using hb
        rw [if_neg hb] at hBt
        have hr : r ≤ k := by have := cnt_le (Fin.tail B); omega
        have : ∀ ρ : Fin (k + 1), (univ.filter fun t =>
            decide (ρ.val < r) = B 0 ∧
              samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r) =
                Fin.tail B).card =
            if ¬ ρ.val < r then r.factorial * (k - r).factorial else 0 := by
          intro ρ
          by_cases hρ : ρ.val < r
          · simp [hρ, hb']
          · simp only [hρ, decide_false, hb', true_and, if_false, not_false_eq_true, if_true]
            exact card_samp w C base k (j + 1) _ r (Fin.tail B) (by omega)
        rw [sum_congr rfl fun ρ _ => this ρ, sum_ite, sum_const_zero, add_zero, sum_const,
          card_fin_ge _ _ (by omega), smul_eq_mul]
        rw [show k + 1 - r = (k - r) + 1 by omega, Nat.factorial_succ]
        ring
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem sampGate_apply_C (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ C =
      wnat w ((mem C).val - if ρ.val < (mem C).val then 1 else 0) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨0, by simp [sampGate]⟩
theorem sampGate_apply_a (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m) :
    (sampGate w C a k h).apply mem ρ a = bitw w (decide (ρ.val < (mem C).val)) := by
  exact Gate.apply_addr (sampGate w C a k h) mem ρ ⟨1, by simp [sampGate]⟩
theorem sampGate_apply_other (w C a k : ℕ) (h : C ≠ a) (mem : ℕ → Word w) (ρ : Fin (sampGate w C a k h).m)
    (b : ℕ) (hb1 : b ≠ C) (hb2 : b ≠ a) : (sampGate w C a k h).apply mem ρ b = mem b := by
  apply Gate.apply_of_not_mem
  intro i
  fin_cases i <;> simp [sampGate] <;> omega
theorem run_sampC_frame (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (a : ℕ), a ≠ C →
    (a < base + j ∨ base + j + k ≤ a) → Circuit.run (sampC w C base k j h) t mem a = mem a
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, j, h, t, mem, a, haC, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) a = _
      rw [run_sampC_frame w C base k (j + 1) _ t _ a haC (by omega)]
      exact sampGate_apply_other w C (base + j) k _ mem ρ a haC (by omega)
theorem run_sampC_bits (w C base : ℕ) : ∀ (k j : ℕ) (h : base + j + k ≤ C)
    (t : (sampC w C base k j h).Tape) (mem : ℕ → Word w) (r : ℕ), r < 2 ^ w →
    mem C = wnat w r → ∀ i : Fin k,
      Circuit.run (sampC w C base k j h) t mem (base + j + i) = bitw w (samp w C base k j h t r i)
  | 0, _, _, _, _, _, _, _, i => i.elim0
  | k + 1, j, h, t, mem, r, hr, hC, i => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (sampC w C base k (j + 1) _) t
        ((sampGate w C (base + j) k (by omega)).apply mem ρ) (base + j + i) =
          bitw w ((Fin.cons (decide (ρ.val < r))
            (samp w C base k (j + 1) (by omega) t (if ρ.val < r then r - 1 else r)) :
              Fin (k + 1) → Bool) i)
      have hCv : (mem C).val = r := by rw [hC]; exact wnat_val hr
      refine Fin.cases ?_ (fun i' => ?_) i
      · rw [run_sampC_frame w C base k (j + 1) _ t _ _ (by simp; omega) (by simp)]
        simp only [Fin.val_zero, add_zero, Fin.cons_zero]
        rw [sampGate_apply_a, hCv]
      · have hm : (sampGate w C (base + j) k (by omega)).apply mem ρ C =
            wnat w (if ρ.val < r then r - 1 else r) := by
          rw [sampGate_apply_C, hCv]
          split_ifs <;> rfl
        have := run_sampC_bits w C base k (j + 1) (by omega) t _
          (if ρ.val < r then r - 1 else r) (by split_ifs <;> omega) hm i'
        simp only [Fin.val_succ, Fin.cons_succ]
        rw [show base + j + (i'.val + 1) = base + (j + 1) + i'.val by omega, this]
def cntGate (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C) : Gate (Word w) where
  k := 2
  addr := ![s * i, C]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, wnat w ((v 1).val + if mark (v 0) then 1 else 0)]
theorem cntGate_apply_C (w s C i : ℕ) (mark : Word w → Bool) (h : s * i ≠ C)
    (mem : ℕ → Word w) (ρ : Fin (cntGate w s C i mark h).m) :
    (cntGate w s C i mark h).apply mem ρ C =
      wnat w ((mem C).val + if mark (mem (s * i)) then 1 else 0) :=
  Gate.apply_addr (cntGate w s C i mark h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)
theorem lt_of_mul {s j k C : ℕ} (hs : 0 < s) (h : s * (j + (k + 1)) ≤ C) : s * j < C := by
  have : s * j < s * (j + (k + 1)) := Nat.mul_lt_mul_of_pos_left (by omega) hs
  omega
theorem mul_mono' {s j k C : ℕ} (h : s * (j + (k + 1)) ≤ C) : s * (j + 1 + k) ≤ C := by
  rwa [show j + 1 + k = j + (k + 1) by omega]
def cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (k j : ℕ) → s * (j + k) ≤ C → Circuit (Word w)
  | 0, _, _ => []
  | k + 1, j, h => cntGate w s C j mark (lt_of_mul hs h).ne ::
      cntC w s C mark hs k (j + 1) (mul_mono' h)
theorem cntC_cost (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).cost = 2 * k
  | 0, _, _ => rfl
  | k + 1, j, h => by
      rw [cntC, cost_cons, cntC_cost w s C mark hs k (j + 1)]
      simp only [cntGate]; ring
theorem cntC_arity (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).MaxArity 2
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => maxArity_cons (by simp [cntGate]) (cntC_arity w s C mark hs k (j + 1) _)
theorem cntC_det (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ k j h, (cntC w s C mark hs k j h).Deterministic
  | 0, _, _ => fun g hg => by simp [cntC] at hg
  | k + 1, j, h => by
      intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · rfl
      · exact cntC_det w s C mark hs k (j + 1) _ g hg
theorem run_cntC (w s C : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    ∀ (k j : ℕ) (h : s * (j + k) ≤ C) (t : (cntC w s C mark hs k j h).Tape)
    (mem : ℕ → Word w), (mem C).val + k < 2 ^ w → ∀ a,
      Circuit.run (cntC w s C mark hs k j h) t mem a =
        if a = C then
          wnat w ((mem C).val + ∑ i : Fin k, if mark (mem (s * (j + i))) then 1 else 0)
        else mem a
  | 0, j, h, t, mem, hk, a => by
      show mem a = _
      split_ifs with ha
      · subst ha; simp only [univ_eq_empty, sum_empty, add_zero]
        exact (Fin.ext (wnat_val (by omega))).symm
      · rfl
  | k + 1, j, h, t, mem, hk, a => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (cntC w s C mark hs k (j + 1) _) t
        ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ) a = _
      have hjC : s * j < C := lt_of_mul hs h
      have hother : ∀ b, b ≠ C →
          (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ b = mem b := by
        intro b hb
        by_cases hbj : b = s * j
        · subst hbj
          exact Gate.apply_addr (cntGate w s C j mark (lt_of_mul hs h).ne) mem ρ
            (⟨0, Nat.two_pos⟩ : Fin 2)
        · apply Gate.apply_of_not_mem
          intro i; fin_cases i <;> simp [cntGate] <;> omega
      have hgC : (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C =
          wnat w ((mem C).val + if mark (mem (s * j)) then 1 else 0) :=
        cntGate_apply_C w s C j mark _ mem ρ
      have hgCv : ((cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ C).val =
          (mem C).val + if mark (mem (s * j)) then 1 else 0 := by
        rw [hgC]; apply wnat_val; split_ifs <;> omega
      rw [run_cntC w s C mark hs k (j + 1) _ t _ (by rw [hgCv]; split_ifs <;> omega) a]
      split_ifs with ha
      · rw [hgCv, Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, Fin.val_succ]
        have : ∀ i : Fin k, (cntGate w s C j mark (lt_of_mul hs h).ne).apply mem ρ
            (s * (j + 1 + i)) = mem (s * (j + (i + 1))) := by
          intro i
          rw [hother _ ?_, show j + 1 + i.val = j + (i.val + 1) by omega]
          have : s * (j + 1 + i) < s * (j + (k + 1)) :=
            Nat.mul_lt_mul_of_pos_left (by omega) hs
          omega
        simp only [this]
        congr 1
        ring
      · exact hother a ha
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem uprob_equiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (E : Ω' → Prop) :
    uprob (fun ω => E (e ω)) = uprob E := by
  classical
  rw [uprob_eq, uprob_eq, Fintype.card_congr e]
  congr 2
  refine Finset.card_bij (fun ω _ => e ω) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩
theorem card_filter_equiv_fst {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : X → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).1).card = (univ.filter P).card * Fintype.card Y := by
  rw [← card_univ (α := Y), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩
theorem card_filter_equiv_snd {T X Y : Type*} [Fintype T] [Fintype X] [Fintype Y]
    (e : T ≃ X × Y) (P : Y → Prop) [DecidablePred P] :
    (univ.filter fun t => P (e t).2).card = Fintype.card X * (univ.filter P).card := by
  rw [← card_univ (α := X), ← card_product]
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro a ha; simpa using ha
  · intro a _ b _ h; exact e.injective h
  · intro b hb; exact ⟨e.symm b, by simpa using hb, by simp⟩
def zeroGate (w C : ℕ) : Gate (Word w) where
  k := 1
  addr := ![C]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![Word.zero w]
theorem zeroGate_apply (w C : ℕ) (mem : ℕ → Word w) (ρ : Fin (zeroGate w C).m) (a : ℕ) :
    (zeroGate w C).apply mem ρ a = if a = C then Word.zero w else mem a := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (zeroGate w C) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [zeroGate]; exact Ne.symm h
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
variable {W : Type}
abbrev CP := {p : ℕ × ℕ // p.1 ≠ p.2}
def copyGate (a b : ℕ) (h : a ≠ b) : Gate W where
  k := 2
  addr := ![a, b]
  addr_inj := two_inj h
  m := 1
  m_pos := Nat.one_pos
  f := fun v _ => ![v 0, v 0]
theorem copyGate_apply (a b : ℕ) (h : a ≠ b) (mem : ℕ → W) (ρ : Fin (copyGate a b h : Gate W).m)
    (c : ℕ) : (copyGate a b h : Gate W).apply mem ρ c = if c = b then mem a else mem c := by
  split_ifs with hc
  · rw [hc]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨1, Nat.one_lt_two⟩ : Fin 2)
  · by_cases hca : c = a
    · rw [hca]; exact Gate.apply_addr (copyGate a b h) mem ρ (⟨0, Nat.two_pos⟩ : Fin 2)
    · apply Gate.apply_of_not_mem
      intro i; fin_cases i <;> simp [copyGate] <;> omega
def copyC (ps : List CP) : Circuit W := ps.map fun p => copyGate p.1.1 p.1.2 p.2
theorem copyC_cost (ps : List CP) : (copyC ps : Circuit W).cost = 2 * ps.length := by
  induction ps with
  | nil => simp [copyC, cost_nil]
  | cons p ps ih =>
      simp only [copyC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]
      simp [copyGate]; ring
theorem copyC_arity (ps : List CP) : (copyC ps : Circuit W).MaxArity 2 := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [copyGate]
theorem copyC_det (ps : List CP) : (copyC ps : Circuit W).Deterministic := by
  intro g hg
  simp only [copyC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl
def Safe (ps : List CP) : Prop := ps.Pairwise fun p q => p.1.2 ≠ q.1.2 ∧ p.1.2 ≠ q.1.1
theorem run_copyC_other : ∀ (ps : List CP) (t : (copyC ps : Circuit W).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1.2 ≠ a) → Circuit.run (copyC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate p.1.1 p.1.2 p.2 : Gate W).apply mem ρ) a = _
      rw [run_copyC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), copyGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]
theorem run_copyC_dst : ∀ (ps : List CP), Safe ps → ∀ (t : (copyC ps : Circuit W).Tape)
    (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (copyC ps) t mem p.1.2 = mem p.1.1
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hsafe, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (copyC ps) t ((copyGate q.1.1 q.1.2 q.2 : Gate W).apply mem ρ) p.1.2 = _
      rw [Safe, List.pairwise_cons] at hsafe
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_copyC_other ps t _ _ (fun r hr => Ne.symm (hsafe.1 r hr).1), copyGate_apply, if_pos rfl]
      · rw [run_copyC_dst ps hsafe.2 t _ p hp, copyGate_apply,
          if_neg (Ne.symm (hsafe.1 p hp).2)]
def setGate (a : ℕ) (v : W) : Gate W where
  k := 1
  addr := ![a]
  addr_inj := fun i j _ => Subsingleton.elim i j
  m := 1
  m_pos := Nat.one_pos
  f := fun _ _ => ![v]
theorem setGate_apply (a : ℕ) (v : W) (mem : ℕ → W) (ρ : Fin (setGate a v).m) (c : ℕ) :
    (setGate a v).apply mem ρ c = if c = a then v else mem c := by
  split_ifs with h
  · rw [h]; exact Gate.apply_addr (setGate a v) mem ρ (⟨0, Nat.one_pos⟩ : Fin 1)
  · apply Gate.apply_of_not_mem
    intro i; fin_cases i; simp [setGate]; exact Ne.symm h
def setC (ps : List (ℕ × W)) : Circuit W := ps.map fun p => setGate p.1 p.2
theorem setC_cost (ps : List (ℕ × W)) : (setC ps).cost = ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simp only [setC, List.map_cons] at ih ⊢
      rw [cost_cons, ih]; simp [setGate]; ring
theorem setC_arity (ps : List (ℕ × W)) : (setC ps).MaxArity 1 := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  simp [setGate]
theorem setC_det (ps : List (ℕ × W)) : (setC ps).Deterministic := by
  intro g hg
  simp only [setC, List.mem_map] at hg
  obtain ⟨p, _, rfl⟩ := hg
  rfl
theorem run_setC_other : ∀ (ps : List (ℕ × W)) (t : (setC ps).Tape) (mem : ℕ → W)
    (a : ℕ), (∀ p ∈ ps, p.1 ≠ a) → Circuit.run (setC ps) t mem a = mem a
  | [], _, _, _, _ => rfl
  | p :: ps, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate p.1 p.2).apply mem ρ) a = _
      rw [run_setC_other ps t _ a (fun q hq => ha q (List.mem_cons_of_mem _ hq)), setGate_apply,
        if_neg (Ne.symm (ha p List.mem_cons_self))]
theorem run_setC_mem : ∀ (ps : List (ℕ × W)), ps.Pairwise (fun p q => p.1 ≠ q.1) →
    ∀ (t : (setC ps).Tape) (mem : ℕ → W), ∀ p ∈ ps, Circuit.run (setC ps) t mem p.1 = p.2
  | [], _, _, _, p, hp => by simp at hp
  | q :: ps, hd, t, mem, p, hp => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (setC ps) t ((setGate q.1 q.2).apply mem ρ) p.1 = _
      rw [List.pairwise_cons] at hd
      rcases List.mem_cons.1 hp with rfl | hp
      · rw [run_setC_other ps t _ _ (fun r hr => Ne.symm (hd.1 r hr)), setGate_apply, if_pos rfl]
      · exact run_setC_mem ps hd.2 t _ p hp
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
variable {W : Type}
def shiftGate (g : Gate W) (d : ℕ) : Gate W where
  k := g.k
  addr := fun i => g.addr i + d
  addr_inj := fun i j h => g.addr_inj (by simpa using h)
  m := g.m
  m_pos := g.m_pos
  f := g.f
def shiftC (c : Circuit W) (d : ℕ) : Circuit W := c.map fun g => shiftGate g d
def tapeShift (d : ℕ) : (c : Circuit W) → Circuit.Tape (shiftC c d) ≃ c.Tape
  | [] => Equiv.refl _
  | g :: c => (Equiv.refl (Fin g.m)).prodCongr (tapeShift d c)
theorem shiftC_cost (c : Circuit W) (d : ℕ) : (shiftC c d).cost = c.cost := by
  simp [shiftC, Circuit.cost, Function.comp_def, shiftGate]
theorem shiftC_arity {c : Circuit W} {K : ℕ} (h : c.MaxArity K) (d : ℕ) :
    (shiftC c d).MaxArity K := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'
theorem shiftC_sample {c : Circuit W} {M : ℕ} (h : c.MaxSample M) (d : ℕ) :
    (shiftC c d).MaxSample M := by
  intro g hg
  simp only [shiftC, List.mem_map] at hg
  obtain ⟨g', hg', rfl⟩ := hg
  exact h g' hg'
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
theorem run_shiftC_low (d : ℕ) : ∀ (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W)
    (a : ℕ), a < d → Circuit.run (shiftC c d) t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run (shiftC c d) t ((shiftGate g d).apply mem ρ) a = _
      rw [run_shiftC_low d c t _ a ha, shiftGate_apply_low g d mem ρ a ha]
theorem run_shiftC_high (d : ℕ) : ∀ (c : Circuit W) (t : (shiftC c d).Tape) (mem : ℕ → W),
    (fun b => Circuit.run (shiftC c d) t mem (b + d)) =
      Circuit.run c (tapeShift d c t) (fun b => mem (b + d))
  | [], _, _ => rfl
  | g :: c, t, mem => by
      obtain ⟨ρ, t⟩ := t
      show (fun b => Circuit.run (shiftC c d) t ((shiftGate g d).apply mem ρ) (b + d)) =
        Circuit.run c (tapeShift d c t) (g.apply (fun b => mem (b + d)) ρ)
      rw [run_shiftC_high d c t]
      congr 1
      funext b
      exact shiftGate_apply_high g d mem ρ b
def bnd (c : Circuit W) : ℕ := (c.map fun g => ∑ i, (g.addr i + 1)).sum
theorem run_frame : ∀ (c : Circuit W) (t : c.Tape) (mem : ℕ → W) (a : ℕ), bnd c ≤ a →
    Circuit.run c t mem a = mem a
  | [], _, _, _, _ => rfl
  | g :: c, t, mem, a, ha => by
      obtain ⟨ρ, t⟩ := t
      show Circuit.run c t (g.apply mem ρ) a = _
      have hb : bnd (g :: c) = (∑ i, (g.addr i + 1)) + bnd c := by simp [bnd]
      rw [run_frame c t _ a (by omega)]
      apply Gate.apply_of_not_mem
      intro i hi
      have : g.addr i + 1 ≤ ∑ j, (g.addr j + 1) :=
        Finset.single_le_sum (f := fun j => g.addr j + 1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def firstBlock (n₀ n₁ : ℕ) : Fin (n₀ + n₁) → Bool := fun i => decide ((i : ℕ) < n₀)
theorem blockPerm_castAdd {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
    (i : Fin n₀) : OptShuffle.blockPerm π₀ π₁ (Fin.castAdd n₁ i) = Fin.castAdd n₁ (π₀ i) := by
  simp [OptShuffle.blockPerm]
theorem blockPerm_natAdd {n₀ n₁ : ℕ} (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁))
    (j : Fin n₁) : OptShuffle.blockPerm π₀ π₁ (Fin.natAdd n₀ j) = Fin.natAdd n₀ (π₁ j) := by
  simp [OptShuffle.blockPerm]
theorem bP_pres {n₀ n₁ : ℕ} (p : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) :
    firstBlock n₀ n₁ ∘ bP p = firstBlock n₀ n₁ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Function.comp, bP, blockPerm_castAdd, firstBlock, Fin.coe_castAdd]
    simp
  · simp only [Function.comp, bP, blockPerm_natAdd, firstBlock, Fin.coe_natAdd]
    simp
theorem bP_inj {n₀ n₁ : ℕ} : Function.Injective (bP (n₀ := n₀) (n₁ := n₁)) := by
  rintro ⟨π₀, π₁⟩ ⟨π₀', π₁'⟩ h
  simp only [bP] at h
  have h0 : π₀ = π₀' := by
    ext i
    have := congrArg (fun f : Equiv.Perm (Fin (n₀ + n₁)) => (f (Fin.castAdd n₁ i) : ℕ)) h
    simpa [blockPerm_castAdd] using this
  have h1 : π₁ = π₁' := by
    ext j
    have := congrArg (fun f : Equiv.Perm (Fin (n₀ + n₁)) => (f (Fin.natAdd n₀ j) : ℕ)) h
    simpa [blockPerm_natAdd] using this
  rw [h0, h1]
theorem bP_surj {n₀ n₁ : ℕ} (ρ : Equiv.Perm (Fin (n₀ + n₁)))
    (hρ : firstBlock n₀ n₁ ∘ ρ = firstBlock n₀ n₁) : ∃ p, bP p = ρ := by
  have hm : ∀ k, ((ρ k : ℕ) < n₀ ↔ (k : ℕ) < n₀) := by
    intro k
    have := congrFun hρ k
    simp only [Function.comp, firstBlock] at this
    simpa using this
  let f₀ : Fin n₀ → Fin n₀ := fun i => ⟨ρ (Fin.castAdd n₁ i), (hm _).2 (by simp)⟩
  let f₁ : Fin n₁ → Fin n₁ := fun j => ⟨ρ (Fin.natAdd n₀ j) - n₀, by
    have h1 : ¬ ((ρ (Fin.natAdd n₀ j) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have := (ρ (Fin.natAdd n₀ j)).2
    omega⟩
  have hf₀ : Function.Injective f₀ := by
    intro a b h
    have : ρ (Fin.castAdd n₁ a) = ρ (Fin.castAdd n₁ b) := Fin.ext (by simpa [f₀] using h)
    have := ρ.injective this
    exact Fin.castAdd_injective _ _ this
  have hf₁ : Function.Injective f₁ := by
    intro a b h
    have ha : ¬ ((ρ (Fin.natAdd n₀ a) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have hb : ¬ ((ρ (Fin.natAdd n₀ b) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    have h' : (ρ (Fin.natAdd n₀ a) : ℕ) = ρ (Fin.natAdd n₀ b) := by
      simp only [f₁, Fin.mk.injEq] at h; omega
    have := ρ.injective (Fin.ext h')
    exact Fin.natAdd_injective _ _ this
  let π₀ := Equiv.ofBijective f₀ (Finite.injective_iff_bijective.1 hf₀)
  let π₁ := Equiv.ofBijective f₁ (Finite.injective_iff_bijective.1 hf₁)
  refine ⟨(π₀, π₁), ?_⟩
  ext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [bP, blockPerm_castAdd, Fin.coe_castAdd]
    rfl
  · simp only [bP, blockPerm_natAdd, Fin.coe_natAdd]
    have h1 : ¬ ((ρ (Fin.natAdd n₀ j) : ℕ) < n₀) := fun h => by
      have := (hm _).1 h; simp at this
    show n₀ + ((ρ (Fin.natAdd n₀ j) : ℕ) - n₀) = _
    omega
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit OptCompact Finset
def DistStmt : Prop :=
  ∀ (w s n : ℕ) (hs : 0 < s) (mark : Word w → Bool) (hn : n < 2 ^ w),
    ∃ c : Circuit (Word w), c.Deterministic ∧ c.MaxArity 8 ∧ c.cost ≤ 2 ^ 1000 * s * n ∧
      ∃ σ : (Fin n → Bool) → (Fin n → Bool) → Equiv.Perm (Fin n),
      ∀ (x : Fin n → Rec w s) (A : Fin n → Bool),
        countMarked (fun r => mark (header hs r)) x = (Finset.univ.filter fun i => A i = true).card →
        ∀ t : c.Tape,
          readRecs w s n 0 (c.run t (loadRecsBits x A))
              = x ∘ σ (fun i => mark (header hs (x i))) A ∧
          IsDistribution (fun r => mark (header hs r)) x A
            (readRecs w s n 0 (c.run t (loadRecsBits x A)))
theorem loadRecs_header {w s n : ℕ} (hs : 0 < s) (x : Fin n → Rec w s) (i : Fin n) :
    loadRecs x (s * i) = header hs (x i) := by
  have h : s * i < s * n := Nat.mul_lt_mul_of_pos_left i.2 hs
  unfold loadRecs header
  rw [dif_pos h]
  have e1 : (⟨s * i / s, by rw [Nat.mul_div_cancel_left _ hs]; exact i.2⟩ : Fin n)
      = i := Fin.ext (by simp [Nat.mul_div_cancel_left _ hs])
  have e2 : (⟨s * i % s, Nat.mod_lt _ hs⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext (by simp)
  dsimp only
  rw [e1, e2]
theorem loadRecs_high {w s n : ℕ} (x : Fin n → Rec w s) (a : ℕ) (ha : s * n ≤ a) :
    loadRecs x a = Word.zero w := by
  unfold loadRecs; rw [dif_neg (by omega)]
theorem maxArity_mono {W : Type} {c : Circuit W} {K L : ℕ} (h : c.MaxArity K) (hKL : K ≤ L) :
    c.MaxArity L := fun g hg => (h g hg).trans hKL
theorem maxSample_mono {W : Type} {c : Circuit W} {K L : ℕ} (h : c.MaxSample K) (hKL : K ≤ L) :
    c.MaxSample L := fun g hg => (h g hg).trans hKL
section RD
variable (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s)
abbrev rdC1 : Circuit (Word w) := cntC w s (s * n + n) mark hs n 0 (by simp)
abbrev rdC2 : Circuit (Word w) := sampC w (s * n + n) (s * n) n 0 (by omega)
abbrev rdC3 : Circuit (Word w) := [zeroGate w (s * n + n)]
abbrev rdPre : Circuit (Word w) := rdC1 w s n mark hs ++ (rdC2 w s n ++ rdC3 w s n)
def rdProj (t : (rdPre w s n mark hs).Tape) : (rdC2 w s n).Tape :=
  (tapeAppend (rdC2 w s n) (rdC3 w s n)
    (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).2).1
def rdA (t : (rdPre w s n mark hs).Tape) (r : ℕ) : Fin n → Bool :=
  samp w (s * n + n) (s * n) n 0 (by omega) (rdProj w s n mark hs t) r
theorem run_rdPre (hn : n < 2 ^ w) (x : Fin n → Rec w s) (t : (rdPre w s n mark hs).Tape) :
    Circuit.run (rdPre w s n mark hs) t (loadRecs x) =
      loadRecsBits x (rdA w s n mark hs t (cnt fun i => mark (header hs (x i)))) := by
  set r := cnt fun i => mark (header hs (x i)) with hr
  have hrn : r ≤ n := cnt_le _
  unfold rdPre
  rw [run_append, run_append]
  set t1 := (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).1
  set t23 := (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n) t).2
  set t2 := (tapeAppend (rdC2 w s n) (rdC3 w s n) t23).1
  set t3 := (tapeAppend (rdC2 w s n) (rdC3 w s n) t23).2
  have hC0 : (loadRecs x (s * n + n)).val = 0 := by
    rw [loadRecs_high x _ (by omega)]; rfl
  have h1 : ∀ a, Circuit.run (rdC1 w s n mark hs) t1 (loadRecs x) a =
      if a = s * n + n then wnat w r else loadRecs x a := by
    intro a
    unfold rdC1
    rw [run_cntC w s _ mark hs n 0 _ t1 _ (by rw [hC0]; omega) a]
    split_ifs
    · congr 1
      rw [hC0, zero_add, hr, cnt_eq_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [zero_add, loadRecs_header hs x i]
    · rfl
  set mem1 := Circuit.run (rdC1 w s n mark hs) t1 (loadRecs x)
  have hmem1C : mem1 (s * n + n) = wnat w r := by rw [h1]; simp
  funext a
  show (zeroGate w (s * n + n)).apply (Circuit.run (rdC2 w s n) t2 mem1) t3.1 a = _
  rw [zeroGate_apply]
  unfold loadRecsBits
  by_cases haC : a = s * n + n
  · rw [if_pos haC, dif_neg (by omega), loadRecs_high x _ (by omega)]
  rw [if_neg haC]
  by_cases hab : s * n ≤ a ∧ a < s * n + n
  · rw [dif_pos hab]
    obtain ⟨i, rfl⟩ : ∃ i, a = s * n + 0 + i := ⟨a - s * n, by omega⟩
    have := run_sampC_bits w (s * n + n) (s * n) n 0 (by omega) t2 mem1 r (by omega) hmem1C
      ⟨i, by omega⟩
    simp only at this
    rw [this]
    unfold bitw rdA rdProj
    simp only [add_zero, Nat.add_sub_cancel_left]
    rfl
  · rw [dif_neg hab]
    rw [show Circuit.run (rdC2 w s n) t2 mem1 a = mem1 a from
      run_sampC_frame w (s * n + n) (s * n) n 0 (by omega) t2 mem1 a haC (by omega)]
    rw [h1, if_neg haC]
end RD
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem divmod {d q r : ℕ} (hr : r < d) : (d * q + r) / d = q ∧ (d * q + r) % d = r := by
  have hd : 0 < d := by omega
  exact (Nat.div_mod_unique hd).2 ⟨by ring, hr⟩
theorem loadRecs_apply {w s n : ℕ} (x : Fin n → Rec w s) (i : Fin n) (j : Fin s) :
    loadRecs x (s * i + j) = x i j := by
  have hs : 0 < s := by have := j.2; omega
  have h : s * i + j < s * n := by
    have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s i.2
    have := j.2; rw [Nat.mul_add] at *; omega
  obtain ⟨h1, h2⟩ := divmod (q := (i : ℕ)) j.2
  unfold loadRecs
  rw [dif_pos h]
  dsimp only
  congr 1
  · exact Fin.ext h1
  · exact Fin.ext h2
theorem mul_lt_of {s i n j : ℕ} (hi : i < n) (hj : j < s) : s * i + j < s * n := by
  have : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s hi
  rw [Nat.mul_add] at this; omega
def expandPairs (s n : ℕ) : List CP :=
  (List.range (s * n)).reverse.map fun a => ⟨(a, a + a / s + 1), by show a ≠ a + a / s + 1; generalize a / s = q; omega⟩
def compressPairs (s n : ℕ) : List CP :=
  (List.range (s * n)).map fun a => ⟨(a + a / s + 1, a), by show a + a / s + 1 ≠ a; generalize a / s = q; omega⟩
theorem expandPairs_safe (s n : ℕ) : Safe (expandPairs s n) := by
  unfold Safe expandPairs
  rw [List.pairwise_map, List.pairwise_reverse]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  have : a / s ≤ b / s := Nat.div_le_div_right hab.le
  show (b + b / s + 1 ≠ a + a / s + 1) ∧ (b + b / s + 1 ≠ a)
  generalize a / s = qa at *
  generalize b / s = qb at *
  constructor <;> omega
theorem compressPairs_safe (s n : ℕ) : Safe (compressPairs s n) := by
  unfold Safe compressPairs
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  show (a ≠ b) ∧ (a ≠ b + b / s + 1)
  generalize b / s = qb
  constructor <;> omega
theorem expandPairs_length (s n : ℕ) : (expandPairs s n).length = s * n := by
  simp [expandPairs]
theorem compressPairs_length (s n : ℕ) : (compressPairs s n).length = s * n := by
  simp [compressPairs]
def tagPairs {w : ℕ} (s n : ℕ) (tag : ℕ → Word w) : List (ℕ × Word w) :=
  (List.range n).map fun i => ((s + 1) * i, tag i)
theorem tagPairs_nodup {w : ℕ} (s n : ℕ) (tag : ℕ → Word w) :
    (tagPairs s n tag).Pairwise fun p q => p.1 ≠ q.1 := by
  unfold tagPairs
  rw [List.pairwise_map]
  refine (List.pairwise_lt_range).imp ?_
  intro a b hab
  have : (s + 1) * a < (s + 1) * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
  simp only; omega
def tagged {w s n : ℕ} (x : Fin n → Rec w s) (tag : ℕ → Word w) : Fin n → Rec w (s + 1) :=
  fun i => Fin.cons (tag i) (x i)
abbrev expandC (w s n : ℕ) (tag : ℕ → Word w) : Circuit (Word w) :=
  copyC (expandPairs s n) ++ setC (tagPairs s n tag)
theorem expandC_cost (w s n : ℕ) (tag : ℕ → Word w) :
    (expandC w s n tag).cost = 2 * (s * n) + n := by
  rw [expandC, cost_append, copyC_cost, setC_cost, expandPairs_length]
  simp [tagPairs]
theorem expandC_arity (w s n : ℕ) (tag : ℕ → Word w) : (expandC w s n tag).MaxArity 2 :=
  maxArity_append (copyC_arity _) (maxArity_mono (setC_arity _) (by norm_num))
theorem expandC_det (w s n : ℕ) (tag : ℕ → Word w) : (expandC w s n tag).Deterministic := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [copyC_det _ g h, setC_det _ g h]
theorem run_expandC {w s n : ℕ} (hs : 0 < s) (tag : ℕ → Word w) (x : Fin n → Rec w s)
    (t : (expandC w s n tag).Tape) :
    Circuit.run (expandC w s n tag) t (loadRecs x) = loadRecs (tagged x tag) := by
  unfold expandC
  rw [run_append]
  set t1 := (tapeAppend (copyC (expandPairs s n)) (setC (tagPairs s n tag)) t).1
  set t2 := (tapeAppend (copyC (expandPairs s n)) (setC (tagPairs s n tag)) t).2
  set M1 := Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x)
  funext a
  by_cases hlt : a < (s + 1) * n
  · obtain ⟨i, j, hj, rfl⟩ : ∃ i j, j < s + 1 ∧ a = (s + 1) * i + j :=
      ⟨a / (s + 1), a % (s + 1), Nat.mod_lt _ (by omega), (Nat.div_add_mod a (s + 1)).symm⟩
    have hi : i < n := by
      by_contra h
      have : (s + 1) * n ≤ (s + 1) * i := Nat.mul_le_mul_left _ (by omega)
      omega
    rcases j with _ | j'
    ·
      have hmem : ((s + 1) * i, tag i) ∈ tagPairs s n tag := by
        simp only [tagPairs, List.mem_map, List.mem_range]; exact ⟨i, hi, rfl⟩
      have h1 := run_setC_mem _ (tagPairs_nodup s n tag) t2
        (Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x)) _ hmem
      have h2 : loadRecs (tagged x tag) ((s + 1) * i) = tag i := by
        have := loadRecs_apply (tagged x tag) ⟨i, hi⟩ ⟨0, by omega⟩
        simpa [tagged] using this
      simp only [add_zero]
      rw [h2]
      exact h1
    ·
      have hj' : j' < s := by omega
      have hnot : ∀ p ∈ tagPairs s n tag, p.1 ≠ (s + 1) * i + (j' + 1) := by
        intro p hp
        simp only [tagPairs, List.mem_map, List.mem_range] at hp
        obtain ⟨i', _, rfl⟩ := hp
        have h1 := (divmod (d := s + 1) (q := i') (r := 0) (by omega)).2
        have h2 := (divmod (d := s + 1) (q := i) (r := j' + 1) (by omega)).2
        intro h
        simp only at h
        rw [add_zero, h] at h1
        omega
      rw [run_setC_other _ t2 _ _ hnot]
      have hb : s * i + j' < s * n := mul_lt_of hi hj'
      have hbs : (s * i + j') / s = i := (divmod (d := s) (q := i) (r := j') hj').1
      have hmem : (⟨(s * i + j', s * i + j' + (s * i + j') / s + 1),
          by show s * i + j' ≠ s * i + j' + (s * i + j') / s + 1; generalize (s * i + j') / s = q; omega⟩ : CP)
            ∈ expandPairs s n := by
        simp only [expandPairs, List.mem_map, List.mem_reverse, List.mem_range]
        exact ⟨s * i + j', hb, rfl⟩
      have h1 := run_copyC_dst _ (expandPairs_safe s n) t1 (loadRecs x) _ hmem
      simp only at h1
      rw [hbs] at h1
      rw [show (s + 1) * i + (j' + 1) = s * i + j' + i + 1 by ring]
      refine Eq.trans h1 ?_
      have h2 := loadRecs_apply x ⟨i, hi⟩ ⟨j', hj'⟩
      have h3 := loadRecs_apply (tagged x tag) ⟨i, hi⟩ ⟨j' + 1, hj⟩
      simp only at h2 h3
      rw [h2, show s * i + j' + i + 1 = (s + 1) * i + (j' + 1) by ring, h3]
      simp only [tagged]
      rw [show (⟨j' + 1, hj⟩ : Fin (s + 1)) = Fin.succ ⟨j', hj'⟩ from rfl, Fin.cons_succ]
  ·
    have hz : loadRecs (tagged x tag) a = Word.zero w := loadRecs_high _ _ (by omega)
    rw [hz]
    have hnot : ∀ p ∈ tagPairs s n tag, p.1 ≠ a := by
      intro p hp
      simp only [tagPairs, List.mem_map, List.mem_range] at hp
      obtain ⟨i', hi', rfl⟩ := hp
      have : (s + 1) * (i' + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ hi'
      simp only; rw [Nat.mul_add] at this; omega
    rw [run_setC_other _ t2 M1 a hnot]
    have hnot2 : ∀ p ∈ expandPairs s n, p.1.2 ≠ a := by
      intro p hp
      simp only [expandPairs, List.mem_map, List.mem_reverse, List.mem_range] at hp
      obtain ⟨b, hb, rfl⟩ := hp
      simp only
      have hbs : b / s < n := by
        rw [Nat.div_lt_iff_lt_mul hs]; rw [Nat.mul_comm]; exact hb
      have : b % s < s := Nat.mod_lt _ hs
      have e := Nat.div_add_mod b s
      have : (s + 1) * (b / s + 1) ≤ (s + 1) * n := Nat.mul_le_mul_left _ hbs
      intro h
      rw [Nat.mul_add] at this
      have e2 : (s + 1) * (b / s) = s * (b / s) + b / s := by ring
      omega
    show Circuit.run (copyC (expandPairs s n) : Circuit (Word w)) t1 (loadRecs x) a = _
    rw [run_copyC_other _ t1 _ a hnot2]
    exact loadRecs_high _ _ (by nlinarith)
abbrev compressC (w s n : ℕ) : Circuit (Word w) := copyC (compressPairs s n)
theorem compressC_cost (w s n : ℕ) : (compressC w s n).cost = 2 * (s * n) := by
  rw [compressC, copyC_cost, compressPairs_length]
theorem readRecs_compressC {w s n : ℕ} (hs : 0 < s) (t : (compressC w s n).Tape)
    (M : ℕ → Word w) :
    readRecs w s n 0 (Circuit.run (compressC w s n) t M) =
      fun i j => readRecs w (s + 1) n 0 M i j.succ := by
  funext i j
  unfold readRecs
  set a := s * i + j
  have ha : a < s * n := mul_lt_of i.2 j.2
  have has : a / s = i := (divmod (d := s) (q := i) (r := j) j.2).1
  have hmem : (⟨(a + a / s + 1, a), by show a + a / s + 1 ≠ a; generalize a / s = q; omega⟩ : CP) ∈ compressPairs s n := by
    simp only [compressPairs, List.mem_map, List.mem_range]
    exact ⟨a, ha, rfl⟩
  have := run_copyC_dst _ (compressPairs_safe s n) t M _ hmem
  simp only at this
  rw [zero_add, this, has, zero_add, Fin.val_succ]
  congr 1
  simp only [a]; ring
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def copyBlock (S T L : ℕ) (h : S < T) : List CP :=
  (List.range L).map fun a => ⟨(S + a, T + a), by show S + a ≠ T + a; omega⟩
theorem copyBlock_safe (S T L : ℕ) (h : S < T) (hL : S + L ≤ T) : Safe (copyBlock S T L h) := by
  unfold Safe copyBlock
  rw [List.pairwise_map]
  have : (List.range L).Pairwise fun a b => a < b ∧ b < L := by
    have h1 := List.pairwise_lt_range (n := L)
    have h2 : ∀ b ∈ List.range L, b < L := fun b hb => List.mem_range.1 hb
    rw [List.pairwise_iff_get] at h1 ⊢
    intro i j hij
    exact ⟨h1 i j hij, h2 _ (List.get_mem _ _)⟩
  refine this.imp ?_
  rintro a b ⟨hab, hb⟩
  show T + a ≠ T + b ∧ T + a ≠ S + b
  omega
theorem copyBlock_length (S T L : ℕ) (h : S < T) : (copyBlock S T L h).length = L := by
  simp [copyBlock]
theorem run_copyBlock {W : Type} (S T L : ℕ) (h : S < T) (hL : S + L ≤ T)
    (t : (copyC (copyBlock S T L h) : Circuit W).Tape) (mem : ℕ → W) (a : ℕ) :
    Circuit.run (copyC (copyBlock S T L h)) t mem a =
      if T ≤ a ∧ a < T + L then mem (a - T + S) else mem a := by
  split_ifs with ha
  · have hmem : (⟨(S + (a - T), T + (a - T)), by show S + (a - T) ≠ T + (a - T); omega⟩ : CP) ∈
        copyBlock S T L h := by
      simp only [copyBlock, List.mem_map, List.mem_range]
      exact ⟨a - T, by omega, rfl⟩
    have := run_copyC_dst _ (copyBlock_safe S T L h hL) t mem _ hmem
    simp only at this
    rw [show T + (a - T) = a by omega] at this
    rw [this, Nat.add_comm]
  · apply run_copyC_other
    intro p hp
    simp only [copyBlock, List.mem_map, List.mem_range] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    show T + b ≠ a
    omega
def uniqueTape {W : Type} : (c : Circuit W) → c.Deterministic → Unique c.Tape
  | [], _ => inferInstanceAs (Unique PUnit)
  | g :: c, h => by
      haveI := uniqueTape c (fun g' hg' => h g' (List.mem_cons_of_mem _ hg'))
      have hg : g.m = 1 := h g List.mem_cons_self
      haveI : Unique (Fin g.m) :=
        ⟨⟨⟨0, g.m_pos⟩⟩, fun a => Fin.ext (by have := a.2; simp; omega)⟩
      exact (⟨⟨(default, default)⟩, fun p => Prod.ext (Unique.eq_default _) (Unique.eq_default _)⟩ :
        Unique (Fin g.m × Circuit.Tape c))
def tapeDropDet {W : Type} (a b : Circuit W) (h : a.Deterministic) :
    Circuit.Tape (a ++ b) ≃ b.Tape :=
  haveI := uniqueTape a h
  (tapeAppend a b).trans (Equiv.uniqueProd b.Tape a.Tape)
theorem uprob_prod_fiber {T R Z : Type*} [Fintype T] [Fintype R] [Fintype Z] [DecidableEq Z]
    (f : T → Z) (E : Z → R → Prop) :
    uprob (fun q : T × R => E (f q.1) q.2) =
      ∑ z, uprob (fun t => f t = z) * uprob (fun r => E z r) := by
  classical
  simp only [uprob_eq]
  rw [card_eq_sum_card_fiberwise (f := fun q : T × R => f q.1) (t := univ) (by simp)]
  rw [Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun z _ => ?_
  have : ((univ.filter fun q : T × R => E (f q.1) q.2).filter fun q => f q.1 = z) =
      (univ.filter fun t => f t = z) ×ˢ (univ.filter fun r => E z r) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h2 ▸ h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1 ▸ h2, h1⟩
  rw [this, card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]
theorem uprob_subst {T P R Z : Type*} [Fintype T] [Fintype P] [Fintype R] [Fintype Z]
    [DecidableEq Z] (f : T → Z) (g : P → Z)
    (hfg : ∀ z, uprob (fun t => f t = z) = uprob (fun p => g p = z)) (E : Z → R → Prop) :
    uprob (fun q : T × R => E (f q.1) q.2) = uprob (fun q : P × R => E (g q.1) q.2) := by
  rw [uprob_prod_fiber, uprob_prod_fiber]
  exact sum_congr rfl fun z _ => by rw [hfg]
theorem prob_eq_uprob {W : Type} (c : Circuit W) (E : c.Tape → Prop) : c.prob E = uprob E := rfl
theorem readRecs_loadRecs {w s n : ℕ} (x : Fin n → Rec w s) : readRecs w s n 0 (loadRecs x) = x := by
  funext i j
  unfold readRecs
  rw [zero_add]
  exact loadRecs_apply x i j
theorem append_comp_blockPerm {α : Type*} {n₀ n₁ : ℕ} (x₀ : Fin n₀ → α) (x₁ : Fin n₁ → α)
    (π₀ : Equiv.Perm (Fin n₀)) (π₁ : Equiv.Perm (Fin n₁)) :
    Fin.append (x₀ ∘ π₀) (x₁ ∘ π₁) = Fin.append x₀ x₁ ∘ OptShuffle.blockPerm π₀ π₁ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [blockPerm_castAdd]
  · simp [blockPerm_natAdd]
end OptShuffleAux
end
section
set_option autoImplicit false
namespace CombX.Prune0
open OblivCircuit PerfORAM
variable {W : Type}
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
end CombX.Prune0
end
section
set_option autoImplicit false
namespace CombX.Compact
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Place SmallX.EmbedR960 PerfORAM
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
theorem cTC_cost (w n : ℕ) : (cTC w n).cost ≤ 2 ^ 1000 * 3 * n := by
  unfold cTC; rw [CombX.Prune0.prune_cost]; exact (Classical.epsilon_spec (tc_ex w n)).2.2.1
end CombX.Compact
end
section
set_option autoImplicit false
namespace CombX.RDLoop
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Place CombX.Compact CombX.Loop SmallX.EmbedR960 PerfORAM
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
theorem cRD_cost (w μ : ℕ) : (cRD w μ).cost ≤ 2 ^ 1002 * 3 * μ := by
  unfold cRD; rw [CombX.Prune0.prune_cost]; exact (Classical.epsilon_spec (rd_ex w μ)).2.2.1
end CombX.RDLoop
end
section
set_option autoImplicit false
namespace CombX.CopyORP
open OblivCircuit PerfORAM PerfORAM.Circ
variable {w : ℕ}
section orp
variable (hORP : ORPStmt) (m d : ℕ)
theorem orpG_cost : (orpG hORP w m d).cost ≤ 2 * bsz m := by
  unfold orpG; rw [renC_cost]; unfold cORP; rw [CombX.Prune0.prune_cost]
  exact (Classical.choose_spec (orp_ex hORP w m)).2.2.1
end orp
end CombX.CopyORP
end
section
set_option autoImplicit false
namespace CombX.BuildG
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop SmallX.EmbedR960 PerfORAM
open OblivCircuit (Circuit readRecs)
variable {w : ℕ}
section tails
variable {P : Regs w 990 → Option (CallS w)} {Cm : Regs w 990 → ℕ} {Sm : ℕ}
  {ctl0 : Regs w 990 → Op w 990} (O : Oracle w) (g : BG w) (hc : BCtl g P ctl0 Cm Sm)
  (hg : BGOK g)
theorem dn_of_pcv (s : Regs w 990) (h : pcv s ≠ 0) : dn s = false := by
  simp [dn, h]
end tails
end CombX.BuildG
end
section
set_option autoImplicit false
namespace OblivRAMLib2.Retag
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.TwoChoice OblivRAMLib.CuckooHT
open OblivCircuit (uprob)
variable {w n K : ℕ}
def retag (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K) : Machine w K where
  step r := match M.step r with
    | .query x nx => .query (g x) nx
    | op => op
theorem run_retag (g : (Fin 3 → Word w) → (Fin 3 → Word w)) (M : Machine w K) (O : Oracle w) :
    ∀ fuel r m, (retag g M).run O fuel r m = M.run (O ∘ g) fuel r m := by
  intro fuel
  induction fuel with
  | zero => intro r m; rfl
  | succ f ih =>
    intro r m
    have hs : (retag g M).step r = match M.step r with
      | .query x nx => .query (g x) nx
      | op => op := rfl
    cases h : M.step r with
    | halt => rw [h] at hs; rw [Machine.run, Machine.run, hs, h]
    | read a nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih]
    | write a v nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih]
    | sample m hm nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih]
    | query x nx =>
      rw [h] at hs; rw [Machine.run, Machine.run, hs, h]; simp only [ih, Function.comp]
theorem queriesWithin_retag (τ b : ℕ) (hτ : τ < 2 ^ w) (hb : b + 2 ≤ 2 ^ w) (M : Machine w K) :
    QueriesWithin (retag (tagF τ b) M) τ b 2 := by
  intro r x nx h
  have hs : (retag (tagF τ b) M).step r = match M.step r with
      | .query x nx => .query (tagF τ b x) nx
      | op => op := rfl
  rw [hs] at h
  cases hM : M.step r with
  | query x' nx' =>
    rw [hM] at h
    simp only [Op.query.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have hv : ∀ c, c ≤ 1 → (Word.ofNat w (b + c)).val = b + c :=
      fun c hc => Nat.mod_eq_of_lt (by omega)
    have hτv : (Word.ofNat w τ).val = τ := Nat.mod_eq_of_lt hτ
    simp only [tagF, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨hτv, ?_, ?_⟩ <;> split_ifs <;> simp only [Matrix.cons_val_zero] <;>
      rw [hv _ (by omega)] <;> omega
  | halt => rw [hM] at h; exact absurd h (by simp)
  | read a nx' => rw [hM] at h; exact absurd h (by simp)
  | write a v nx' => rw [hM] at h; exact absurd h (by simp)
  | sample m hm nx' => rw [hM] at h; exact absurd h (by simp)
open OblivRAMLib2.SecX
end OblivRAMLib2.Retag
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
namespace CombX.Close140X
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Call CombX.BuildG CombX.RDLoop CombX.RDBins CombX.FictBins CombX.FictRD CombX.Roles CombX.RoleMem CombX.RouteAll CombX.Compact CombX.PreSub CombX.Coarse CombX.BuildPh CombX.SubIn CombX.Loop CombX.PiF CombX.BinLat CombX.PileLat CombX.Real140Ge CombX.GoodL CombX.Ctl CombX.Look CombX.BinsLat CombX.CombBuild CombX.CombSIn CombX.Close140 SmallX.EmbedR960 CombX.Wrap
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
end CombX.Close140X
end
section
set_option autoImplicit false
namespace CombX.OutM
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.Ctl CombX.Look CombX.RouteA CombX.PhCall CombX.Compact CombX.RDLoop CombX.BuildPh CombX.CopyORP CombX.StashPh CombX.RouteAll CombX.Loop CombX.Place CombX.BuildG CombX.ExtG SmallX.EmbedR960 PerfORAM
variable {w : ℕ}
theorem cmOf_pc (o : OG w) (r : Regs w 990) (h : pcv r ≠ 0) : cmOf o r = cmPc o (pcv r) := by
  simp [cmOf, h]
section pcs
variable (hw : 16 ≤ w)
include hw
theorem pcv_setT (r : Regs w 990) (pc q : ℕ) (f k b c : Word w) (hpc : pc < 65536) :
    pcv (setT r pc q f k b c) = pc := by
  have := aS_pcv hw r pc q f k b c 0 hpc
  rwa [aS, pcv_setCnt] at this
theorem pcv_winS (r : Regs w 990) (W : Regs w 960) (pc : ℕ) (hpc : pc < 65536) :
    pcv (winS r W pc) = pc := pcv_setPc hw _ hpc
theorem ctlA_succ (q : RA) (r s : Regs w 990) (h1 : 100 ≤ pcv r) (h2 : pcv r ≤ 106)
    (h : Succ (ctlA q r) s) : 100 ≤ pcv s ∧ pcv s ≤ 110 := by
  unfold ctlA at h
  split_ifs at h <;> simp only [Succ] at h <;> (try split_ifs at h) <;> (try simp only at h) <;>
    (try split_ifs at h) <;>
    first
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    | (subst h; rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    | omega
theorem ctlS_succ (q : CombX.Samp.RS) (r s : Regs w 990) (h1 : 110 ≤ pcv r) (h2 : pcv r ≤ 113)
    (h : Succ (CombX.Samp.ctlS q r) s) : 110 ≤ pcv s ∧ pcv s ≤ 120 := by
  unfold CombX.Samp.ctlS at h
  split_ifs at h <;> simp only [Succ] at h <;> (try split_ifs at h) <;> (try simp only at h) <;>
    (try split_ifs at h) <;>
    first
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    | (subst h; rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    | (obtain ⟨_, rfl⟩ := h; omega)
    | omega
theorem ctlB_succ (q : CombX.RouteB.RB) (r s : Regs w 990) (h1 : 120 ≤ pcv r) (h2 : pcv r ≤ 131)
    (h : Succ (CombX.RouteB.ctlB q r) s) : 120 ≤ pcv s ∧ pcv s ≤ 140 := by
  unfold CombX.RouteB.ctlB at h
  split_ifs at h <;> simp only [Succ] at h <;> (try split_ifs at h) <;> (try simp only at h) <;>
    (try split_ifs at h) <;>
    first
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_setT hw _ _ _ _ _ _ _ (by omega)]; omega)
    | (subst h; rw [pcv_setT hw _ _ _ _ _ _ _ (by omega)]; omega)
    | omega
theorem ctlRD_succ (q : RDP) (r s : Regs w 990) (h12 : pcv r = 150 ∨ pcv r = 152)
    (h : Succ (ctlRD q r) s) : 150 ≤ pcv s ∧ pcv s ≤ 160 := by
  unfold ctlRD at h
  split_ifs at h <;> simp only [Succ] at h <;> (try split_ifs at h) <;> (try simp only at h) <;>
    (try split_ifs at h) <;>
    first
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; omega)
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_winS hw _ _ _ (by norm_num)]; omega)
    | omega
theorem ctlBL_succ (q : BLP w) (r s : Regs w 990) (hq : q.p0 < 65536 ∧ q.p1 < 65536 ∧ q.pe < 65536)
    (h12 : pcv r = q.p0 ∨ pcv r = q.p2) (h : Succ (ctlBL q r) s) :
    pcv s = q.p0 ∨ pcv s = q.p1 ∨ pcv s = q.pe := by
  unfold ctlBL at h
  split_ifs at h <;> simp only [Succ] at h <;> (try split_ifs at h) <;> (try simp only at h) <;>
    (try split_ifs at h) <;>
    first
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_setT hw _ _ _ _ _ _ _ (by omega)]; omega)
    | (obtain ⟨_, rfl⟩ := h; rw [pcv_winS hw _ _ _ (by omega)]; omega)
    | omega
theorem entO_succ (r : Regs w 990) (W : Regs w 960) (pc : ℕ) (hpc : pc < 65536) (s : Regs w 990)
    (h : Succ (entO r W pc) s) : pcv s = pc := by
  unfold entO at h; simp only [Succ] at h; obtain ⟨_, rfl⟩ := h; exact pcv_winS hw _ _ _ hpc
theorem stuck_succ (r s : Regs w 990) (h : Succ (stuck r) s) : s = r := by
  unfold stuck at h; simp only [Succ] at h; obtain ⟨_, rfl⟩ := h; rfl
theorem fin_succ (r s : Regs w 990) (h : Succ (.sample 1 Nat.one_pos (fun _ => fin r)) s) :
    dn s = true := by
  simp only [Succ] at h; obtain ⟨_, rfl⟩ := h; exact dn_fin hw r
theorem ctlG_succ (g : BG w) (r s : Regs w 990) (h1 : 100 ≤ pcv r) (h2 : pcv r ≤ 240)
    (h : Succ (ctlG g r) s) : dn s = true ∨ (100 ≤ pcv s ∧ pcv s ≤ 240) := by
  unfold ctlG at h
  by_cases c1 : 100 ≤ pcv r ∧ pcv r ≤ 106
  · rw [if_pos c1] at h; have := ctlA_succ hw _ r s c1.1 c1.2 h; right; omega
  rw [if_neg c1] at h
  by_cases c2 : 110 ≤ pcv r ∧ pcv r ≤ 113
  · rw [if_pos c2] at h; have := ctlS_succ hw _ r s c2.1 c2.2 h; right; omega
  rw [if_neg c2] at h
  by_cases c3 : 120 ≤ pcv r ∧ pcv r ≤ 131
  · rw [if_pos c3] at h; have := ctlB_succ hw _ r s c3.1 c3.2 h; right; omega
  rw [if_neg c3] at h
  by_cases c4 : pcv r = 140
  · rw [if_pos c4] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c4] at h
  by_cases c5 : pcv r = 150 ∨ pcv r = 152
  · rw [if_pos c5] at h; have := ctlRD_succ hw _ r s c5 h; right; omega
  rw [if_neg c5] at h
  by_cases c6 : pcv r = 160
  · rw [if_pos c6] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c6] at h
  by_cases c7 : pcv r = 170 ∨ pcv r = 172
  · rw [if_pos c7] at h
    have := ctlBL_succ hw g.qBL r s (by simp only [BG.qBL]; norm_num) c7 h
    simp only [BG.qBL] at this; right; omega
  rw [if_neg c7] at h
  by_cases c8 : pcv r = 180
  · rw [if_pos c8] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c8] at h
  by_cases c9 : pcv r = 190
  · rw [if_pos c9] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c9] at h
  by_cases c10 : pcv r = 200
  · rw [if_pos c10] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c10] at h
  by_cases c11 : pcv r = 220
  · rw [if_pos c11] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c11] at h
  by_cases c12 : pcv r = 230
  · rw [if_pos c12] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c12] at h
  by_cases c13 : pcv r = 240
  · rw [if_pos c13] at h; left; exact fin_succ hw r s h
  rw [if_neg c13] at h
  have := stuck_succ hw r s h; subst this; right; omega
theorem ctlE_succ (e : EG w) (r s : Regs w 990) (h1 : 300 ≤ pcv r) (h2 : pcv r ≤ 370)
    (h : Succ (ctlE e r) s) : dn s = true ∨ (300 ≤ pcv s ∧ pcv s ≤ 370) := by
  unfold ctlE at h
  by_cases c1 : pcv r = 300
  · rw [if_pos c1] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c1] at h
  by_cases c2 : pcv r = 310 ∨ pcv r = 312
  · rw [if_pos c2] at h
    have := ctlBL_succ hw e.qBE r s (by simp only [EG.qBE]; norm_num) c2 h
    simp only [EG.qBE] at this; right; omega
  rw [if_neg c2] at h
  by_cases c3 : pcv r = 320
  · rw [if_pos c3] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c3] at h
  by_cases c4 : pcv r = 330
  · rw [if_pos c4] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c4] at h
  by_cases c5 : pcv r = 340
  · rw [if_pos c5] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c5] at h
  by_cases c6 : pcv r = 350
  · rw [if_pos c6] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c6] at h
  by_cases c7 : pcv r = 360
  · rw [if_pos c7] at h; have := entO_succ hw _ _ _ (by norm_num) s h; right; omega
  rw [if_neg c7] at h
  by_cases c8 : pcv r = 370
  · rw [if_pos c8] at h; left; exact fin_succ hw r s h
  rw [if_neg c8] at h
  have := stuck_succ hw r s h; subst this; right; omega
end pcs
section nohalt
theorem ctlA_ne (q : RA) (r : Regs w 990) (h1 : 100 ≤ pcv r) (h2 : pcv r ≤ 106) :
    ctlA q r ≠ .halt := by
  unfold ctlA; dsimp only
  split_ifs <;> first | omega | (intro h; cases h)
theorem ctlB_ne (q : CombX.RouteB.RB) (r : Regs w 990) (h1 : 120 ≤ pcv r) (h2 : pcv r ≤ 131) :
    CombX.RouteB.ctlB q r ≠ .halt := by
  unfold CombX.RouteB.ctlB; dsimp only
  split_ifs <;> first | omega | (intro h; cases h)
theorem ctlS_ne (q : CombX.Samp.RS) (r : Regs w 990) : CombX.Samp.ctlS q r ≠ .halt := by
  unfold CombX.Samp.ctlS
  split_ifs <;> first | omega | (intro h; cases h)
theorem ctlRD_ne (q : RDP) (r : Regs w 990) (h : pcv r = 150 ∨ pcv r = 152) : ctlRD q r ≠ .halt := by
  unfold ctlRD
  split_ifs <;> first | omega | (intro h; cases h)
theorem ctlBL_ne (q : BLP w) (r : Regs w 990) (h : pcv r = q.p0 ∨ pcv r = q.p2) :
    ctlBL q r ≠ .halt := by
  unfold ctlBL
  split_ifs <;> first | omega | (intro h; cases h)
theorem ctlG_ne (g : BG w) (r : Regs w 990) (h1 : 100 ≤ pcv r) (h2 : pcv r ≤ 240) :
    ctlG g r ≠ .halt := by
  unfold ctlG
  by_cases c1 : 100 ≤ pcv r ∧ pcv r ≤ 106
  · rw [if_pos c1]; exact ctlA_ne _ r c1.1 c1.2
  rw [if_neg c1]
  by_cases c2 : 110 ≤ pcv r ∧ pcv r ≤ 113
  · rw [if_pos c2]; exact ctlS_ne _ r
  rw [if_neg c2]
  by_cases c3 : 120 ≤ pcv r ∧ pcv r ≤ 131
  · rw [if_pos c3]; exact ctlB_ne _ r c3.1 c3.2
  rw [if_neg c3]
  by_cases c4 : pcv r = 140
  · rw [if_pos c4]; intro h; cases h
  rw [if_neg c4]
  by_cases c5 : pcv r = 150 ∨ pcv r = 152
  · rw [if_pos c5]; exact ctlRD_ne _ r c5
  rw [if_neg c5]
  by_cases c6 : pcv r = 160
  · rw [if_pos c6]; intro h; cases h
  rw [if_neg c6]
  by_cases c7 : pcv r = 170 ∨ pcv r = 172
  · rw [if_pos c7]; exact ctlBL_ne _ r c7
  rw [if_neg c7]
  split_ifs <;> intro h <;> cases h
theorem ctlE_ne (e : EG w) (r : Regs w 990) : ctlE e r ≠ .halt := by
  unfold ctlE
  by_cases c2 : pcv r = 310 ∨ pcv r = 312
  · by_cases c1 : pcv r = 300
    · rw [if_pos c1]; intro h; cases h
    rw [if_neg c1, if_pos c2]; exact ctlBL_ne _ r c2
  split_ifs <;> intro h <;> cases h
end nohalt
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
theorem bin_bd {a s j B S : ℕ} (hj : j < B) (h : a + s * B ≤ S) : a + s * j + s ≤ S := by
  have := Nat.mul_le_mul_left s (show j + 1 ≤ B from hj)
  rw [Nat.mul_add, Nat.mul_one] at this; omega
theorem bin_bd' {a s j B S : ℕ} (hj : j < B) (h : a + B * s ≤ S) : a + j * s + s ≤ S := by
  have := Nat.mul_le_mul_right s (show j + 1 ≤ B from hj)
  rw [Nat.add_mul, Nat.one_mul] at this; omega
theorem call_gen (o : OG w) (hk : OGOK o) (r : Regs w 990) (c : CallS w) (k : ℕ)
    (hr : ∀ s, c.ret s = setPc s k) (hp : pcv r ≠ 0) (hk0 : k ≠ 0) (hk1 : k < 65536)
    (hcl : cmPc o k = cmPc o (pcv r)) (hC : c.C ≤ cmPc o (pcv r)) (hS : c.base + c.Sp ≤ o.Sm) :
    dn r = false ∧ c.C ≤ cmOf o r ∧ c.base + c.Sp ≤ o.Sm ∧
    (∀ x : Regs w 960, cmOf o (ext r x) = cmOf o r ∧ dn (ext r x) = false) ∧
    dn (c.ret r) = false ∧ cnt (c.ret r) = cnt r ∧ cmOf o (c.ret r) = cmOf o r := by
  have hw := hk.hw
  have hpk : pcv (setPc r k) = k := pcv_setPc hw r hk1
  refine ⟨dn_of_pcv r hp, by rw [cmOf_pc o r hp]; exact hC, hS, fun x => ?_, ?_, ?_, ?_⟩
  · have hx := pcv_ext r x
    exact ⟨by rw [cmOf_pc o _ (by rw [hx]; exact hp), cmOf_pc o r hp, hx],
      dn_of_pcv _ (by rw [hx]; exact hp)⟩
  · rw [hr]; exact dn_of_pcv _ (by rw [hpk]; exact hk0)
  · rw [hr]; exact CombX.Look.cnt_setPc r k
  · rw [hr, cmOf_pc o _ (by rw [hpk]; exact hk0), cmOf_pc o r hp, hpk, hcl]
theorem call_L (o : OG w) (hk : OGOK o) (r : Regs w 990) (c : CallS w) (k : ℕ)
    (hr : ∀ s, c.ret s = setPc s k) (hp : pcv r ≠ 0 ∧ pcv r < 100) (hk0 : k ≠ 0 ∧ k < 100)
    (hC : c.C ≤ o.Cl) (hS : c.base + c.Sp ≤ o.Sm) :
    dn r = false ∧ c.C ≤ cmOf o r ∧ c.base + c.Sp ≤ o.Sm ∧
    (∀ x : Regs w 960, cmOf o (ext r x) = cmOf o r ∧ dn (ext r x) = false) ∧
    dn (c.ret r) = false ∧ cnt (c.ret r) = cnt r ∧ cmOf o (c.ret r) = cmOf o r :=
  call_gen o hk r c k hr hp.1 hk0.1 (by omega)
    (by unfold cmPc; rw [if_pos hk0.2, if_pos hp.2]) (by unfold cmPc; rw [if_pos hp.2]; exact hC) hS
theorem call_B (o : OG w) (hk : OGOK o) (r : Regs w 990) (c : CallS w) (k : ℕ)
    (hr : ∀ s, c.ret s = setPc s k) (hp : 100 ≤ pcv r ∧ pcv r < 300) (hk0 : 100 ≤ k ∧ k < 300)
    (hC : c.C ≤ o.Cb) (hS : c.base + c.Sp ≤ o.Sm) :
    dn r = false ∧ c.C ≤ cmOf o r ∧ c.base + c.Sp ≤ o.Sm ∧
    (∀ x : Regs w 960, cmOf o (ext r x) = cmOf o r ∧ dn (ext r x) = false) ∧
    dn (c.ret r) = false ∧ cnt (c.ret r) = cnt r ∧ cmOf o (c.ret r) = cmOf o r :=
  call_gen o hk r c k hr (by omega) (by omega) (by omega)
    (by unfold cmPc; rw [if_neg (by omega), if_pos hk0.2, if_neg (by omega), if_pos hp.2])
    (by unfold cmPc; rw [if_neg (by omega), if_pos hp.2]; exact hC) hS
theorem call_E (o : OG w) (hk : OGOK o) (r : Regs w 990) (c : CallS w) (k : ℕ)
    (hr : ∀ s, c.ret s = setPc s k) (hp : 300 ≤ pcv r) (hk0 : 300 ≤ k ∧ k < 65536)
    (hC : c.C ≤ o.Ce) (hS : c.base + c.Sp ≤ o.Sm) :
    dn r = false ∧ c.C ≤ cmOf o r ∧ c.base + c.Sp ≤ o.Sm ∧
    (∀ x : Regs w 960, cmOf o (ext r x) = cmOf o r ∧ dn (ext r x) = false) ∧
    dn (c.ret r) = false ∧ cnt (c.ret r) = cnt r ∧ cmOf o (c.ret r) = cmOf o r :=
  call_gen o hk r c k hr (by omega) (by omega) hk0.2
    (by unfold cmPc; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)])
    (by unfold cmPc; rw [if_neg (by omega), if_neg (by omega)]; exact hC) hS
theorem pcv_s1 (hw : 16 ≤ w) (r : Regs w 990) : pcv (s1 r) = 10 := pcv_setPc hw _ (by norm_num)
theorem pcv_s12 (hw : 16 ≤ w) (r : Regs w 990) (u : ℕ) (cmd : Fin 3 → Word w) :
    pcv (s12 r u cmd) = 12 := pcv_setPc hw _ (by norm_num)
theorem pcv_s14 (hw : 16 ≤ w) (r : Regs w 990) : pcv (s14 r) = 14 := pcv_setPc hw _ (by norm_num)
theorem guardOK (o : OG w) (hk : OGOK o) : GuardOK (PO o) dn (cmOf o) o.Sm (ctlO o) where
  ctlDep := PO_ctlDep o
  dSet := fun s k => dn_setCnt s k
  cmSet := fun s k => by
    have e0 : (setCnt s k) 0 = s 0 := CombX.Look.setCnt_lo s k 0 (by norm_num)
    simp only [cmOf, pcv_setCnt, e0]
  cmBound := fun r => by
    unfold cmOf cmPc; split_ifs <;> first | exact hk.hCl | exact hk.hCb | exact hk.hCe
  haltD := fun r h => by
    by_contra hd
    unfold ctlO at h; rw [if_neg hd] at h
    by_cases h0 : pcv r = 0
    · rw [if_pos h0] at h; unfold lookCtl stuck at h
      split_ifs at h <;> first | cases h | omega
    rw [if_neg h0] at h
    by_cases h1 : pcv r = 11 ∨ pcv r = 13 ∨ pcv r = 15
    · rw [if_pos h1] at h; unfold lookCtl at h
      split_ifs at h <;> first | (cases h; done) | (rcases h1 with h1 | h1 | h1 <;> omega)
    rw [if_neg h1] at h
    by_cases h2 : 100 ≤ pcv r ∧ pcv r ≤ 240
    · rw [if_pos h2] at h; exact ctlG_ne o.e.g r h2.1 h2.2 h
    rw [if_neg h2] at h
    by_cases h3 : 300 ≤ pcv r ∧ pcv r ≤ 370
    · rw [if_pos h3] at h; exact ctlE_ne o.e r h
    rw [if_neg h3] at h; unfold stuck at h; cases h
  doneHalt := fun r hd => ⟨PO_pc0 o r (dn_pcv r hd), by unfold ctlO; rw [if_pos hd]⟩
  ctlCm := fun r _ hd s hs => by
    have hw := hk.hw
    unfold ctlO at hs
    rw [if_neg (by simp [hd])] at hs
    by_cases h0 : pcv r = 0
    · rw [if_pos h0] at hs
      by_cases a1 : r 0 = wd w 1
      · rw [if_pos a1] at hs; unfold lookCtl at hs; rw [if_pos h0] at hs
        simp only [Succ] at hs; obtain ⟨_, rfl⟩ := hs
        right; rw [cmOf_pc o _ (by rw [pcv_s1 hw]; norm_num), pcv_s1 hw]
        simp [cmOf, cmPc, h0, a1]
      rw [if_neg a1] at hs
      by_cases a2 : r 0 = Word.zero w
      · rw [if_pos a2] at hs
        have a2' : r 0 ≠ wd w 2 := by
          rw [a2, ← wd_zero']; exact wd_ne' hw (by norm_num) (by norm_num) (by norm_num)
        simp only [Succ] at hs; obtain ⟨_, rfl⟩ := hs
        right; rw [cmOf_pc o _ (by rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; norm_num),
          pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]
        simp [cmOf, cmPc, h0, a1, a2']
      rw [if_neg a2] at hs
      by_cases a3 : r 0 = wd w 2
      · rw [if_pos a3] at hs
        simp only [Succ] at hs; obtain ⟨_, rfl⟩ := hs
        right; rw [cmOf_pc o _ (by rw [pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]; norm_num),
          pcv_setT hw _ _ _ _ _ _ _ (by norm_num)]
        unfold cmOf; rw [if_pos h0, if_neg a1, if_pos a3]; simp [cmPc]
      rw [if_neg a3] at hs
      right; rw [stuck_succ hw r s hs]
    rw [if_neg h0] at hs
    by_cases h1 : pcv r = 11 ∨ pcv r = 13 ∨ pcv r = 15
    · rw [if_pos h1] at hs; unfold lookCtl at hs; rw [if_neg h0] at hs
      rcases h1 with h1 | h1 | h1
      · rw [if_pos h1] at hs
        split_ifs at hs <;> simp only [Succ] at hs <;> obtain ⟨_, rfl⟩ := hs <;> right <;>
          rw [cmOf_pc o _ (by rw [pcv_s12 hw]; norm_num), cmOf_pc o r h0, pcv_s12 hw, h1] <;>
          simp [cmPc]
      · rw [if_neg (by omega), if_pos h1] at hs
        simp only [Succ] at hs; obtain ⟨_, rfl⟩ := hs; right
        rw [cmOf_pc o _ (by rw [pcv_s14 hw]; norm_num), cmOf_pc o r h0, pcv_s14 hw, h1]
        simp [cmPc]
      · rw [if_neg (by omega), if_neg (by omega), if_pos h1] at hs
        left; exact fin_succ hw r s hs
    rw [if_neg h1] at hs
    by_cases h2 : 100 ≤ pcv r ∧ pcv r ≤ 240
    · rw [if_pos h2] at hs
      rcases ctlG_succ hw o.e.g r s h2.1 h2.2 hs with h | h
      · left; exact h
      · right; rw [cmOf_pc o _ (by omega), cmOf_pc o r h0]; unfold cmPc
        split_ifs <;> first | rfl | omega
    rw [if_neg h2] at hs
    by_cases h3 : 300 ≤ pcv r ∧ pcv r ≤ 370
    · rw [if_pos h3] at hs
      rcases ctlE_succ hw o.e r s h3.1 h3.2 hs with h | h
      · left; exact h
      · right; rw [cmOf_pc o _ (by omega), cmOf_pc o r h0]; unfold cmPc
        split_ifs <;> first | rfl | omega
    rw [if_neg h3] at hs
    right; rw [stuck_succ hw r s hs]
  call := fun r c h => by
    have hw := hk.hw
    unfold PO at h
    by_cases h1 : pcv r ≤ 15
    · rw [if_pos h1] at h
      by_cases h12 : pcv r = 12 ∧ ¬ (r uR).val < o.p.B
      · rw [if_pos h12] at h; cases h
      rw [if_neg h12] at h
      unfold lookP at h
      split_ifs at h with ha hb hc
      · cases h
        exact call_L o hk r _ 11 (fun _ => rfl) (by omega) (by norm_num) hk.hpC hk.sP
      · cases h
        have hu : (r uR).val < o.p.B := by
          by_contra hh; exact h12 ⟨hb, hh⟩
        exact call_L o hk r _ 13 (fun _ => rfl) (by omega) (by norm_num) hk.hpC (bin_bd' hu hk.sB)
      · cases h
        exact call_L o hk r _ 15 (fun _ => rfl) (by omega) (by norm_num) hk.hpC hk.sC
    rw [if_neg h1] at h
    by_cases h2 : 100 ≤ pcv r ∧ pcv r ≤ 240
    · rw [if_pos h2] at h
      unfold selG at h
      have hB := hk.hgC
      split_ifs at h
      · cases h; exact call_B o hk r _ 150 (fun _ => rfl) (by omega) (by norm_num) hB hk.sT
      · cases h
        exact call_B o hk r _ 152 (fun _ => rfl) (by omega) (by norm_num) hB
          (bin_bd (by assumption) hk.sBins)
      · cases h; exact call_B o hk r _ 170 (fun _ => rfl) (by omega) (by norm_num) hB hk.sT
      · cases h
        exact call_B o hk r _ 172 (fun _ => rfl) (by omega) (by norm_num) hB
          (bin_bd (by assumption) hk.sBins)
      · cases h; exact call_B o hk r _ 190 (fun _ => rfl) (by omega) (by norm_num) hB hk.sI
      · cases h; exact call_B o hk r _ 200 (fun _ => rfl) (by omega) (by norm_num) hB hk.sCC
      · cases h; exact call_B o hk r _ 220 (fun _ => rfl) (by omega) (by norm_num) hB hk.sE
      · cases h; exact call_B o hk r _ 230 (fun _ => rfl) (by omega) (by norm_num) hB hk.sO
      · cases h
        refine call_B o hk r _ 240 (fun _ => rfl) (by omega) (by norm_num) hB ?_
        show 3 * o.e.g.q.n + 3 * o.e.g.m + (3 * o.e.g.m + bsz o.e.g.m) ≤ o.Sm
        have := hk.sO; omega
    rw [if_neg h2] at h
    by_cases h3 : 300 ≤ pcv r ∧ pcv r ≤ 370
    · rw [if_pos h3] at h
      unfold selE at h
      have hE := hk.heC
      split_ifs at h
      · cases h; exact call_E o hk r _ 310 (fun _ => rfl) (by omega) (by norm_num) hE hk.sT
      · cases h
        exact call_E o hk r _ 312 (fun _ => rfl) (by omega) (by norm_num) hE
          (bin_bd (by assumption) hk.sBins)
      · cases h; exact call_E o hk r _ 330 (fun _ => rfl) (by omega) (by norm_num) hE hk.sCC
      · cases h; exact call_E o hk r _ 340 (fun _ => rfl) (by omega) (by norm_num) hE hk.sA
      · cases h; exact call_E o hk r _ 350 (fun _ => rfl) (by omega) (by norm_num) hE hk.sX
      · cases h; exact call_E o hk r _ 360 (fun _ => rfl) (by omega) (by norm_num) hE hk.sX
      · cases h
        refine call_E o hk r _ 370 (fun _ => rfl) (by omega) (by norm_num) hE ?_
        show 0 + o.e.SpO ≤ o.Sm
        have := hk.sOut; omega
    rw [if_neg h3] at h; cases h
end CombX.OutM
end
section
set_option autoImplicit false
namespace CombX.GdLMass
open OblivRAM OblivRAMLib CombX.BuildG CombX.RoleMem CombX.Outer140 CombX.RealCloseQ CombX.Load OptBins
open OblivCircuit (uprob)
open scoped ENNReal
variable {w : ℕ}
theorem close_good {A γ : Type*} (W : PMF A) (G : A → Prop) (P Q : A → PMF γ)
    (hPQ : ∀ a, G a → P a = Q a) :
    Close (W.bind P) (W.bind Q) ((W.toOuterMeasure {a | ¬ G a}).toReal) := by
  classical
  have hfin : W.toOuterMeasure {a | ¬ G a} ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (by
      rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe W]
      exact ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a)
  refine CombX.Close140X.close_mix W P Q (fun a z => if G a then P a z else 0)
    (fun a z => by split_ifs <;> simp)
    (fun a z => by
      by_cases h : G a
      · simp [h, hPQ a h]
      · simp [h])
    (fun a => if G a then 0 else 1) (fun a => ?_) _ ENNReal.toReal_nonneg ?_
  · split_ifs with h
    · simp
    · simp
  · rw [ENNReal.ofReal_toReal hfin, PMF.toOuterMeasure_apply]
    refine le_of_eq (tsum_congr fun a => ?_)
    by_cases h : G a
    · simp [h]
    · simp [h, Set.indicator]
end CombX.GdLMass
end
section
set_option autoImplicit false
namespace CombX.Params
open OblivCircuit OptBins CombX.Load
variable {n l : ℕ}
theorem two_pow_xx_le (hl : 1 ≤ l) : 2 ^ xx l ≤ l := Nat.pow_log_le_self 2 (by omega)
theorem lt_two_pow_xx : l < 2 ^ (xx l + 1) := Nat.lt_pow_succ_log_self (by norm_num) l
theorem xx_le_log (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : 9 * xx l ≤ Nat.log 2 n := by
  have h1 : 2 ^ (9 * xx l) ≤ n := by
    calc 2 ^ (9 * xx l) ≤ 2 ^ (11 * xx l) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ xx l) ^ 11 := by rw [← pow_mul]; ring_nf
      _ ≤ l ^ 11 := Nat.pow_le_pow_left (two_pow_xx_le hl) 11
      _ ≤ n := hn
  exact Nat.le_log_of_pow_le (by norm_num) h1
theorem bmu_eq (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : BB n l * mu l = 2 ^ Nat.log 2 n := by
  unfold BB mu; rw [← pow_add]; congr 1; have := xx_le_log hl hn; omega
theorem n_pos (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : 0 < n :=
  lt_of_lt_of_le (Nat.one_le_pow _ _ (by omega)) hn
theorem bmu_le (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : BB n l * mu l ≤ n := by
  rw [bmu_eq hl hn]; exact Nat.pow_log_le_self 2 (n_pos hl hn).ne'
theorem lt_bmu (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) : n < 2 * (BB n l * mu l) := by
  rw [bmu_eq hl hn, ← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) n
theorem l9_le (hl : 1 ≤ l) : l ^ 9 ≤ 512 * mu l := by
  have h := lt_two_pow_xx (l := l)
  have : l ^ 9 ≤ (2 ^ (xx l + 1)) ^ 9 := Nat.pow_le_pow_left h.le 9
  calc l ^ 9 ≤ (2 ^ (xx l + 1)) ^ 9 := this
    _ = 512 * mu l := by unfold mu; rw [← pow_mul]; ring_nf
end CombX.Params
end
section
set_option autoImplicit false
namespace CombX.C6XW
open OblivRAM OblivHT OblivHT2
open scoped ENNReal
variable {w n : ℕ}
open Classical in
noncomputable def keyU (I : Fin n → Elem w) (U : Finset (Fin n)) (k : Word w) : Option (Fin n) :=
  if h : ∃ i, i ∈ U ∧ ∃ v, I i = some (k, v) then some (Classical.choose h) else none
end CombX.C6XW
end
section
set_option autoImplicit false
namespace CombX.C6XS
open OblivRAM OblivHT OblivHT2 CombX.BuildG CombX.FictBins CombX.Roles CombX.PreSub CombX.SubIn CombX.PileLat CombX.RoleMem CombX.C6XW CombX.CombSIn
variable {w n : ℕ}
noncomputable def sE (I : Fin n → Elem w) (U : Finset (Fin n)) (γ : Equiv.Perm (Fin n)) :
    Elem w → Elem w
  | none => none
  | some (k, v) =>
    match keyU I U k with
    | none => some (k, v)
    | some i => I (γ i)
end CombX.C6XS
end
section
set_option autoImplicit false
namespace CombX.R2Inst
open OblivRAM CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RouteAll CombX.CombSIn CombX.CopyORP
variable {w : ℕ}
namespace Inp
variable (d : Inp w)
theorem bC_eq : d.bC = d.q.binA + d.cOff := by
  unfold bC cOff; rw [ovA_eq]; omega
end Inp
end CombX.R2Inst
end
section
set_option autoImplicit false
namespace CombX.R2Inst
open OblivRAM CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RouteAll CombX.CombSIn CombX.CopyORP CombX.CombBuild CombX.ExpORP CombX.ExtTail CombX.ExtSrc CombX.ExtRec CombX.ExtJunk
variable {w : ℕ}
namespace Inp
variable (d : Inp w)
theorem binA_lt_ovA : d.q.binA + d.B * d.st ≤ d.q.ovA := by
  rw [d.ovA_eq, Nat.mul_comm]; omega
theorem ovA_ge : 3 * d.n + 6 * d.m ≤ d.q.ovA := by
  have := d.W0_ge; rw [d.ovA_eq, d.binA_eq]; omega
variable (hnT : d.n ≤ d.NT)
include hnT
end Inp
section sizes
variable (d : Inp w) (hl : 64 ≤ d.l) (hln : d.l ^ 11 ≤ d.n)
  (hmb : d.mb = 2 * (d.l + 1) ∨ d.mb = 0)
include hl hln
theorem n_le_Bμ : d.n ≤ d.B * d.μ := by
  have := Params.lt_bmu (n := d.n) (l := d.l) (by omega) hln
  show d.n ≤ Params.BB d.n d.l * (4 * Params.mu d.l)
  nlinarith
theorem n_le_NT : d.n ≤ d.NT := by
  have := n_le_Bμ d hl hln; unfold Inp.NT; omega
theorem Bμ_le : d.B * d.μ ≤ 4 * d.n := by
  have := Params.bmu_le (n := d.n) (l := d.l) (by omega) hln
  show Params.BB d.n d.l * (4 * Params.mu d.l) ≤ 4 * d.n
  nlinarith
omit hln in
include hmb in
theorem mb_le : d.mb ≤ Params.mu d.l := by
  have h9 := Params.l9_le (l := d.l) (by omega)
  have h2 : 2 * (d.l + 1) * 512 ≤ d.l ^ 9 := by
    have h3 : d.l ^ 3 ≤ d.l ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    have e3 : d.l ^ 3 = d.l * d.l * d.l := by ring
    have h4 : 64 * 64 ≤ d.l * d.l := Nat.mul_le_mul hl hl
    nlinarith
  rcases hmb with h | h <;> rw [h] <;> omega
include hmb in
theorem NC_le : d.NC ≤ d.n := by
  have := Params.bmu_le (n := d.n) (l := d.l) (by omega) hln
  have h := mb_le d hl hmb
  show Params.BB d.n d.l * d.mb ≤ d.n
  exact le_trans (Nat.mul_le_mul_left _ h) this
include hmb in
theorem NT_le : d.NT ≤ 6 * d.n := by
  have := Bμ_le d hl hln; have := NC_le d hl hln hmb; have := d.nP_le
  unfold Inp.NT; omega
end sizes
end CombX.R2Inst
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombX.R2Inst
open OblivRAM CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RouteAll CombX.CombSIn CombX.CopyORP CombX.Compact CombX.RDLoop CombX.Place
variable {w : ℕ}
section num
variable (d : Inp w) (hl : 64 ≤ d.l) (hln : d.l ^ 11 ≤ d.n)
include hl hln
theorem m_sq_le : d.m * d.m ≤ d.n := by
  have h1 : d.m * d.m ≤ 64 * (d.l * d.l) := by unfold Inp.m; nlinarith
  have h3 : d.l ^ 4 ≤ d.l ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
  have e4 : d.l ^ 4 = (d.l * d.l) * (d.l * d.l) := by ring
  have h4 : 64 ≤ d.l * d.l := by nlinarith
  have : 64 * (d.l * d.l) ≤ (d.l * d.l) * (d.l * d.l) := Nat.mul_le_mul_right _ h4
  omega
theorem m_le_n : d.m ≤ d.n := by
  have := m_sq_le d hl hln
  have hm : 1 ≤ d.m := by unfold Inp.m; omega
  nlinarith
theorem bsz_le : bsz d.m ≤ 2 ^ 1006 * d.n := by
  have hc : Nat.clog 2 d.m ≤ d.m := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hm : 1 ≤ d.m := by unfold Inp.m; omega
  have h1 : d.m * (Nat.clog 2 d.m + 1) ≤ 2 * (d.m * d.m) := by nlinarith
  have := m_sq_le d hl hln
  unfold bsz
  calc 2 ^ 1003 * 3 * d.m * (Nat.clog 2 d.m + 1) = 2 ^ 1003 * 3 * (d.m * (Nat.clog 2 d.m + 1)) := by
        ring
    _ ≤ 2 ^ 1003 * 3 * (2 * (d.m * d.m)) := Nat.mul_le_mul_left _ h1
    _ ≤ 2 ^ 1003 * 3 * (2 * d.n) := by gcongr
    _ ≤ 2 ^ 1006 * d.n := by
        have : 2 ^ 1003 * 3 * (2 * d.n) = (2 ^ 1003 * 6) * d.n := by ring
        rw [this]; exact Nat.mul_le_mul_right _ (by norm_num)
theorem B_le_n : d.B ≤ d.n := by
  have h := Params.bmu_le (n := d.n) (l := d.l) (by omega) hln
  have h2 : Params.BB d.n d.l ≤ Params.BB d.n d.l * Params.mu d.l :=
    Nat.le_mul_of_pos_right _ Params.mu_pos
  exact le_trans h2 h
theorem n_pos : 0 < d.n := Params.n_pos (by omega) hln
variable (hmb : d.mb = 2 * (d.l + 1) ∨ d.mb = 0)
include hmb
theorem XA_le : d.XA + d.SpX ≤ 2 ^ 1104 * d.n := by
  have hb := bsz_le d hl hln; have hB := B_le_n d hl hln; have hBμ := Bμ_le d hl hln
  have hNC := NC_le d hl hln hmb; have hNT := NT_le d hl hln hmb; have hm := m_le_n d hl hln
  have hn1 := n_pos d hl hln
  have hst : d.st * d.B ≤ 2 ^ 1093 * d.n + 3 * d.n := by
    unfold Inp.st
    have e : (2 ^ 1091 * d.μ + 3 * d.mb) * d.B = 2 ^ 1091 * (d.B * d.μ) + 3 * d.NC := by
      unfold Inp.NC; ring
    rw [e]; omega
  unfold Inp.XA Inp.SpX Inp.bC Inp.SpC Inp.SpP
  rw [d.ovA_eq, d.binA_eq]; unfold Inp.W0
  omega
variable (hw : 16 ≤ w) (hnw : 32 * d.n ≤ 2 ^ w) (hW : 2 ^ 1200 ≤ 2 ^ w)
include hw hnw hW
omit hmb hw hW in
theorem n_lt : d.n < 2 ^ w := by have := n_pos d hl hln; omega
omit hW in
theorem ogok (hC : d.C < 2 ^ w * 2 ^ w) (hCl : d.Cl < 2 ^ w * 2 ^ w)
    (hR : 18 * d.n + d.B ≤ d.C) : OGOK d.o where
  hw := hw
  hBw := lt_of_le_of_lt (B_le_n d hl hln) (n_lt d hl hln hnw)
  hClw := hCl
  hCb := hC
  hCl := hCl
  hCe := hC
  hpC := le_rfl
  hgC := le_rfl
  heC := le_rfl
  hR := hR
  hTop := by
    have := XA_le d hl hln hmb
    show d.q.ovA + 3 * d.n ≤ d.Sm
    have : d.q.ovA + 3 * d.n ≤ d.XA := by unfold Inp.XA Inp.bC Inp.SpP; omega
    unfold Inp.Sm; omega
  sP := by
    have := XA_le d hl hln hmb
    show d.q.ovA + d.SpP ≤ d.Sm
    have : d.q.ovA + d.SpP ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    unfold Inp.Sm; omega
  sB := by
    have := XA_le d hl hln hmb; have := d.binA_lt_ovA
    show d.q.binA + d.B * d.st ≤ d.Sm
    have : d.q.ovA ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    unfold Inp.Sm; omega
  sC := by
    have := XA_le d hl hln hmb
    show d.bC + d.SpC ≤ d.Sm
    unfold Inp.Sm; unfold Inp.XA at this; omega
  sT := by
    have := XA_le d hl hln hmb
    show d.q.ovA + d.SpP ≤ d.Sm
    have : d.q.ovA + d.SpP ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    unfold Inp.Sm; omega
  sBins := by
    have := XA_le d hl hln hmb; have := d.binA_lt_ovA
    show d.q.binA + d.st * d.B ≤ d.Sm
    have : d.q.ovA ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    have : d.st * d.B = d.B * d.st := Nat.mul_comm _ _
    unfold Inp.Sm; omega
  sI := by
    have := XA_le d hl hln hmb
    show d.q.binA + (d.cOff + 3 * d.NC + 1) ≤ d.Sm
    have e := d.bC_eq
    have : d.bC + 3 * d.NC + 1 ≤ d.XA := by unfold Inp.XA Inp.SpC; omega
    unfold Inp.Sm; omega
  sCC := by
    have := XA_le d hl hln hmb
    show d.bC + d.SpC ≤ d.Sm
    unfold Inp.Sm; unfold Inp.XA at this; omega
  sE := by
    have := XA_le d hl hln hmb
    show 3 * d.n + d.XA ≤ d.Sm
    have : 3 * d.n ≤ d.SpX := by have := n_le_NT d hl hln; unfold Inp.SpX; omega
    unfold Inp.Sm; omega
  sO := by
    have := XA_le d hl hln hmb
    show 3 * d.n + (6 * d.m + bsz d.m) ≤ d.Sm
    have h1 := d.ovA_ge
    have : d.W0 ≤ d.q.ovA := by rw [d.ovA_eq, d.binA_eq]; omega
    have : d.q.ovA ≤ d.XA := by unfold Inp.XA Inp.bC; omega
    unfold Inp.W0 at *
    unfold Inp.Sm; omega
  sX := by
    have := XA_le d hl hln hmb
    show d.XA + d.SpX ≤ d.Sm
    unfold Inp.Sm; omega
  sA := by
    have := XA_le d hl hln hmb; have hX := d.XA_gt
    show d.q.binA + (d.XA - d.q.binA + 3 * d.NT) ≤ d.Sm
    have : 3 * d.NT ≤ d.SpX := by unfold Inp.SpX; omega
    unfold Inp.Sm; omega
  sOut := by
    have := XA_le d hl hln hmb
    show d.XA + 3 * d.n ≤ d.Sm
    have : 3 * d.n ≤ d.SpX := by have := n_le_NT d hl hln; unfold Inp.SpX; omega
    unfold Inp.Sm; omega
end num
end CombX.R2Inst
end
section
set_option autoImplicit false
namespace CombX.R2Q
open OblivRAM OblivHT2 CombX.Call CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RDLoop CombX.BuildPh SmallX.EmbedR960
variable {w : ℕ}
theorem embedR_noq (c : Circ w) (r : Regs w 960) (x : Fin 3 → Word w) (nx : Word w → Regs w 960) :
    (embedR c).step r ≠ .query x nx := by
  show embedStep c r ≠ _
  unfold embedStep
  rcases gateAt c (idx r) with _ | g
  · intro h; cases h
  · simp only
    split_ifs <;> intro h <;> cases h
def SubM (o : OG w) (M : Machine w 960) : Prop :=
  M = o.p.MP ∨ M = o.p.MB ∨ M = o.p.MC ∨ M = o.e.g.MP ∨ M = o.e.g.MB ∨ M = o.e.g.MC ∨
    ∃ c : Circ w, M = embedR c
theorem PO_M (o : OG w) (r : Regs w 990) (c : CallS w) (h : PO o r = some c) : SubM o c.M := by
  unfold PO at h
  split_ifs at h with h1 h2 h3
  · unfold lookP at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · unfold selG at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      first
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))))
  · unfold selE at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst h <;>
      first
        | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))))
theorem noQ1_of_within (hw : 1 ≤ w) {M : Machine w 960} {τ b : ℕ} (hb : 2 ≤ b)
    (h : QueriesWithin M τ b 2) : NoQ1 M := by
  intro ri x nx hq he
  have := (h ri x nx hq).2.1
  rw [he] at this
  simp only [wd, Word.ofNat] at this
  rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
  omega
end CombX.R2Q
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombX.R2Inst
open OblivRAM CombX.BuildG CombX.ExtG CombX.CopyORP CombX.Compact CombX.RDLoop CombX.Place
variable {w : ℕ}
section cost
variable (d : Inp w) (hl : 64 ≤ d.l) (hln : d.l ^ 11 ≤ d.n)
  (hmb : d.mb = 2 * (d.l + 1) ∨ d.mb = 0)
include hl hln hmb
theorem NC_le_div : d.NC ≤ d.n / d.l ^ 2 := by
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hbm := Params.bmu_le (n := d.n) (l := d.l) (by omega) hln
  have h9 := Params.l9_le (l := d.l) (by omega)
  have hm : d.mb * d.l ^ 2 ≤ Params.mu d.l := by
    have h7 : d.l ^ 2 * (2 * (d.l + 1)) * 512 ≤ d.l ^ 9 := by
      have e : d.l ^ 9 = d.l ^ 2 * d.l ^ 7 := by ring
      rw [e, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have h3 : d.l ^ 3 ≤ d.l ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
      have e3 : d.l ^ 3 = d.l * d.l * d.l := by ring
      have h4 : 64 * 64 ≤ d.l * d.l := Nat.mul_le_mul hl hl
      nlinarith
    rcases hmb with h | h <;> rw [h]
    · nlinarith
    · simp
  calc d.NC * d.l ^ 2 = Params.BB d.n d.l * (d.mb * d.l ^ 2) := by
        show d.B * d.mb * d.l ^ 2 = _; unfold Inp.B; ring
    _ ≤ Params.BB d.n d.l * Params.mu d.l := Nat.mul_le_mul_left _ hm
    _ ≤ d.n := hbm
omit hl hln hmb in
theorem nlog_le (N : ℕ) (hN : N ≤ d.n / d.l ^ 2) :
    N * (Nat.clog 2 N + 1) ≤ d.n / d.l ^ 2 * Nat.clog 2 d.n + d.n := by
  have h1 : N ≤ d.n := le_trans hN (Nat.div_le_self _ _)
  have h2 : Nat.clog 2 N ≤ Nat.clog 2 d.n := Nat.clog_mono_right 2 h1
  have h3 : N * Nat.clog 2 N ≤ d.n / d.l ^ 2 * Nat.clog 2 d.n := Nat.mul_le_mul hN h2
  rw [Nat.mul_succ]; omega
theorem hb_of {tbP tb : List (Bool × ℕ)} {TB : ℕ}
    (htbP : tbP.length ≤ 2 ^ 1100 * (d.nP * (Nat.clog 2 d.nP + 1)))
    (hTB : TB ≤ 2 ^ 1090 * d.μ)
    (htb : tb.length ≤ 2 ^ 1100 * (d.NC * (Nat.clog 2 d.NC + 1))) :
    c1 d.g + 2 * (ccTC w d.n).cost + KRD d.g + tbP.length + d.B * TB +
      2 * (2 * (3 * d.NC)) + tb.length + K200 d.g < Cb d.n d.l := by
  have hn1 := n_pos d hl hln
  have hB := B_le_n d hl hln
  have hBμ := Bμ_le d hl hln
  have hNC := NC_le d hl hln hmb
  have hm := m_le_n d hl hln
  have hbz := bsz_le d hl hln
  have hP := nlog_le d d.nP (le_of_eq rfl)
  have hC := nlog_le d d.NC (NC_le_div d hl hln hmb)
  have e1 : c1 d.g = 18 * d.n + d.B := by show 0 + 6 * d.n + d.B + 12 * d.n = _; omega
  have e2 : (ccTC w d.n).cost ≤ 2 ^ 1001 * 3 * d.n := by
    unfold ccTC; rw [placeC_cost]; have := cTC_cost w d.n; omega
  have e3 : KRD d.g ≤ 2 ^ 1004 * 12 * d.n := by
    show d.B * (2 * (ccRD w d.μ).cost) ≤ _
    unfold ccRD; rw [placeC_cost]
    have h := cRD_cost w d.μ
    calc d.B * (2 * (2 * (cRD w d.μ).cost)) ≤ d.B * (2 * (2 * (2 ^ 1002 * 3 * d.μ))) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ 1004 * 3 * (d.B * d.μ) := by ring
      _ ≤ 2 ^ 1004 * 3 * (4 * d.n) := Nat.mul_le_mul_left _ hBμ
      _ = 2 ^ 1004 * 12 * d.n := by ring
  have e4 : d.B * TB ≤ 2 ^ 1092 * d.n := by
    calc d.B * TB ≤ d.B * (2 ^ 1090 * d.μ) := Nat.mul_le_mul_left _ hTB
      _ = 2 ^ 1090 * (d.B * d.μ) := by ring
      _ ≤ 2 ^ 1090 * (4 * d.n) := Nat.mul_le_mul_left _ hBμ
      _ = 2 ^ 1092 * d.n := by ring
  have e5 : K200 d.g ≤ 24 * d.n + 8 * (2 ^ 1006 * d.n) := by
    unfold K200
    have h1 := orpG_cost d.hORP d.m (3 * d.m) (w := w)
    have h2 := orpG_cost d.hORP d.m 0 (w := w)
    show 2 * (2 * (6 * d.m)) + 2 * (orpG d.hORP w d.m (3 * d.m)).cost +
      2 * (orpG d.hORP w d.m 0).cost ≤ _
    omega
  have e6 : tbP.length ≤ 2 ^ 1100 * (d.n / d.l ^ 2 * Nat.clog 2 d.n) + 2 ^ 1100 * d.n := by
    have := Nat.mul_le_mul_left (2 ^ 1100) hP
    rw [Nat.mul_add] at this; omega
  have e7 : tb.length ≤ 2 ^ 1100 * (d.n / d.l ^ 2 * Nat.clog 2 d.n) + 2 ^ 1100 * d.n := by
    have := Nat.mul_le_mul_left (2 ^ 1100) hC
    rw [Nat.mul_add] at this; omega
  unfold Cb
  omega
theorem hcn_of {teP teB teC : List (Bool × ℕ)}
    (hP : teP.length ≤ 2 ^ 1100 * (d.nP * (Nat.clog 2 d.nP + 1)))
    (hB : teB.length ≤ 2 ^ 1090 * d.μ)
    (hC : teC.length ≤ 2 ^ 1100 * (d.NC * (Nat.clog 2 d.NC + 1))) :
    teP.length + d.B * teB.length + teC.length + K330 d.e < Cb d.n d.l := by
  have hn1 := n_pos d hl hln
  have hBμ := Bμ_le d hl hln
  have hNT := NT_le d hl hln hmb
  have hnP := nlog_le d d.nP (le_of_eq rfl)
  have hnC := nlog_le d d.NC (NC_le_div d hl hln hmb)
  have e4 : d.B * teB.length ≤ 2 ^ 1092 * d.n := by
    calc d.B * teB.length ≤ d.B * (2 ^ 1090 * d.μ) := Nat.mul_le_mul_left _ hB
      _ = 2 ^ 1090 * (d.B * d.μ) := by ring
      _ ≤ 2 ^ 1090 * (4 * d.n) := Nat.mul_le_mul_left _ hBμ
      _ = 2 ^ 1092 * d.n := by ring
  have e5 : K330 d.e ≤ 2 ^ 1010 * d.n := by
    have h1 := cTC_cost w d.NT
    have h2 := cRD_cost w d.n
    show 2 * (2 * (3 * d.NT) + 3 * d.NT) +
      (2 * (ccTC w d.NT).cost + 2 * (ccRD w d.n).cost + 2 * (2 * (3 * d.n))) ≤ _
    unfold ccTC ccRD; rw [placeC_cost, placeC_cost]
    omega
  have e6 : teP.length ≤ 2 ^ 1100 * (d.n / d.l ^ 2 * Nat.clog 2 d.n) + 2 ^ 1100 * d.n := by
    have := Nat.mul_le_mul_left (2 ^ 1100) hnP
    rw [Nat.mul_add] at this; omega
  have e7 : teC.length ≤ 2 ^ 1100 * (d.n / d.l ^ 2 * Nat.clog 2 d.n) + 2 ^ 1100 * d.n := by
    have := Nat.mul_le_mul_left (2 ^ 1100) hnC
    rw [Nat.mul_add] at this; omega
  unfold Cb
  omega
end cost
theorem pow_ge_add (k : ℕ) (hk : 11 ≤ k) : k + 1145 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 11 with h | h
    · have : k = 10 := by omega
      subst this; norm_num
    · have := ih h; rw [pow_succ]; omega
set_option maxRecDepth 20000 in
theorem Cb_lt (n l : ℕ) (hnw : 32 * n ≤ 2 ^ w) (hW : 2 ^ 1200 ≤ 2 ^ w) :
    Cb n l < 2 ^ w * 2 ^ w := by
  have hw : 1200 ≤ w := (Nat.pow_le_pow_iff_right (by norm_num)).1 hW
  have hc : Nat.clog 2 n ≤ w :=
    Nat.clog_le_of_le_pow (le_trans (by omega) hnw)
  have h1 : n / l ^ 2 * Nat.clog 2 n ≤ n * w := Nat.mul_le_mul (Nat.div_le_self _ _) hc
  have h2 : Cb n l ≤ 2 ^ 1139 * (n * (w + 1)) := by
    unfold Cb
    have := Nat.mul_le_mul_left (2 ^ 1139) h1
    have e : 2 ^ 1139 * (n * (w + 1)) = 2 ^ 1139 * n + 2 ^ 1139 * (n * w) := by ring
    omega
  have h3 : w + 1 ≤ 2 ^ (w - 1144) := by have := pow_ge_add (w - 1144) (by omega); omega
  have h4 : 2 ^ 1139 * (n * (w + 1)) ≤ 2 ^ 1139 * (n * 2 ^ (w - 1144)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h3)
  have e5 : 2 ^ 1139 * (n * 2 ^ (w - 1144)) * 32 = n * 32 * 2 ^ (w - 1144) * 2 ^ 1139 := by ring
  have e6 : (2 : ℕ) ^ (w - 1144) * 2 ^ 1139 * 32 = 2 ^ w := by
    rw [← pow_add, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
  have h7 : 2 ^ 1139 * (n * 2 ^ (w - 1144)) * 32 ≤ 2 ^ w * 2 ^ (w - 1144) * 2 ^ 1139 := by
    rw [e5]
    have := Nat.mul_le_mul_right (2 ^ (w - 1144) * 2 ^ 1139) hnw
    calc n * 32 * 2 ^ (w - 1144) * 2 ^ 1139 = 32 * n * (2 ^ (w - 1144) * 2 ^ 1139) := by ring
      _ ≤ 2 ^ w * (2 ^ (w - 1144) * 2 ^ 1139) := this
      _ = 2 ^ w * 2 ^ (w - 1144) * 2 ^ 1139 := by ring
  have h8 : 2 ^ w * 2 ^ (w - 1144) * 2 ^ 1139 * 32 = 2 ^ w * 2 ^ w := by
    rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_assoc (2 ^ (w - 1144)), e6]
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have h9 : 2 ^ 1139 * (n * 2 ^ (w - 1144)) * 32 < 2 ^ w * 2 ^ w * 32 := by
    rw [← h8]
    have : 0 < 2 ^ w * 2 ^ (w - 1144) * 2 ^ 1139 := by positivity
    omega
  have h10 : 2 ^ 1139 * (n * 2 ^ (w - 1144)) < 2 ^ w * 2 ^ w := by omega
  omega
theorem Cb_real (n l : ℕ) (hl : 1 ≤ l) :
    (Cb n l : ℝ) ≤ 2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (l : ℝ) ^ 2) := by
  have hl2 : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
  have hd : ((n / l ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) / (l : ℝ) ^ 2 := by
    rw [le_div_iff₀ hl2]
    have := Nat.div_mul_le_self n (l ^ 2)
    exact_mod_cast this
  have hc : (0 : ℝ) ≤ Nat.clog 2 n := by positivity
  have hn : (0 : ℝ) ≤ n := by positivity
  unfold Cb
  push_cast
  have h1 : ((n / l ^ 2 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ) ≤ (n : ℝ) / (l : ℝ) ^ 2 * Nat.clog 2 n :=
    mul_le_mul_of_nonneg_right hd hc
  have e2 : (2 : ℝ) ^ 1140 = 2 * 2 ^ 1139 := by rw [pow_succ]; ring
  rw [e2]
  generalize hK : (2 : ℝ) ^ 1139 = K
  have hK0 : 0 ≤ K := by rw [← hK]; positivity
  have e : 2 * K * (n : ℝ) * (1 + (Nat.clog 2 n : ℝ) / (l : ℝ) ^ 2) =
      2 * (K * n) + 2 * (K * ((n : ℝ) / (l : ℝ) ^ 2 * Nat.clog 2 n)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]; ring
  rw [e]
  have h2 : 0 ≤ K * n := mul_nonneg hK0 hn
  have h3 : K * (((n / l ^ 2 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ)) ≤
      K * ((n : ℝ) / (l : ℝ) ^ 2 * Nat.clog 2 n) := mul_le_mul_of_nonneg_left h1 hK0
  have h4 : 0 ≤ K * (((n / l ^ 2 : ℕ) : ℝ) * (Nat.clog 2 n : ℝ)) :=
    mul_nonneg hK0 (by positivity)
  nlinarith
end CombX.R2Inst
end
section
set_option autoImplicit false
namespace CombX.R2QW
open OblivRAM OblivHT2 CombX.Call CombX.Ctl CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.RDLoop CombX.BuildPh CombX.RouteA CombX.RouteB CombX.Samp CombX.R2Q SmallX.EmbedR960
variable {w : ℕ}
def QT (t : ℕ) (op : Op w 990) : Prop := ∀ x nx, op = .query x nx → x 2 = wd w t
theorem qt_ite (t : ℕ) {c : Prop} [Decidable c] {a b : Op w 990} (ha : QT t a) (hb : QT t b) :
    QT t (if c then a else b) := by
  split
  · exact ha
  · exact hb
theorem qt_sample (t m : ℕ) (hm : 0 < m) (nx : Fin m → Regs w 990) : QT t (.sample m hm nx) := by
  intro x nx' h; cases h
theorem qt_read (t a : ℕ) (nx : Word w → Regs w 990) : QT t (.read a nx) := by
  intro x nx' h; cases h
theorem qt_write (t a : ℕ) (v : Word w) (nx : Regs w 990) : QT t (.write a v nx) := by
  intro x nx' h; cases h
theorem qt_halt (t : ℕ) : QT (w := w) t .halt := by
  intro x nx' h; cases h
theorem qt_entO (t : ℕ) (r : Regs w 990) (W : Regs w 960) (pc : ℕ) : QT t (entO r W pc) :=
  qt_sample _ _ _ _
theorem qt_stuck (t : ℕ) (r : Regs w 990) : QT t (stuck r) := qt_sample _ _ _ _
theorem qt_ctlA (q : RA) (r : Regs w 990) : QT q.tau (ctlA q r) := by
  unfold ctlA
  dsimp only
  repeat' first
    | apply qt_ite
    | exact qt_sample _ _ _ _
    | exact qt_read _ _ _
    | exact qt_write _ _ _ _
    | exact qt_halt _
  intro x nx h
  injection h with hx
  subst hx
  split_ifs <;> rfl
theorem qt_look (p : LkP w) (r : Regs w 990) : QT p.tau (lookCtl p r) := by
  unfold lookCtl
  repeat' first
    | apply qt_ite
    | exact qt_sample _ _ _ _
    | exact qt_halt _
  intro x nx h
  injection h with hx
  subst hx
  rfl
theorem qt_ctlS (t : ℕ) (q : RS) (r : Regs w 990) : QT t (ctlS q r) := by
  unfold ctlS
  repeat' first
    | apply qt_ite
    | exact qt_sample _ _ _ _
    | exact qt_write _ _ _ _
theorem qt_ctlB (t : ℕ) (q : RB) (r : Regs w 990) : QT t (ctlB q r) := by
  unfold ctlB
  dsimp only
  repeat' first
    | apply qt_ite
    | exact qt_sample _ _ _ _
    | exact qt_read _ _ _
    | exact qt_write _ _ _ _
    | exact qt_halt _
theorem qt_ctlRD (t : ℕ) (q : RDP) (r : Regs w 990) : QT t (ctlRD q r) := by
  unfold ctlRD
  repeat' first
    | apply qt_ite
    | exact qt_sample _ _ _ _
    | exact qt_halt _
theorem qt_ctlBL (t : ℕ) (q : BLP w) (r : Regs w 990) : QT t (ctlBL q r) := by
  unfold ctlBL
  repeat' first
    | apply qt_ite
    | exact qt_sample _ _ _ _
    | exact qt_halt _
theorem qt_ctlG (g : BG w) (r : Regs w 990) : QT g.q.tau (ctlG g r) := by
  unfold ctlG
  repeat' first
    | exact qt_ctlA g.q.qA r
    | exact qt_ctlS _ _ _
    | exact qt_ctlB _ _ _
    | exact qt_ctlRD _ _ _
    | exact qt_ctlBL _ _ _
    | exact qt_entO _ _ _ _
    | exact qt_sample _ _ _ _
    | apply qt_ite
theorem qt_ctlE (t : ℕ) (e : EG w) (r : Regs w 990) : QT t (ctlE e r) := by
  unfold ctlE
  repeat' first
    | exact qt_ctlBL _ _ _
    | exact qt_entO _ _ _ _
    | exact qt_sample _ _ _ _
    | apply qt_ite
theorem qt_ctlO (o : OG w) (hp : o.p.tau = o.e.g.q.tau) (r : Regs w 990) :
    QT o.e.g.q.tau (ctlO o r) := by
  unfold ctlO
  repeat' first
    | exact qt_halt _
    | (rw [← hp]; exact qt_look o.p r)
    | exact qt_ctlG o.e.g r
    | exact qt_ctlE _ o.e r
    | exact qt_stuck _ _
    | exact qt_sample _ _ _ _
    | apply qt_ite
theorem qt_guard (t : ℕ) (D : Regs w 990 → Bool) (Cm : Regs w 990 → ℕ) (Sm : ℕ) (r : Regs w 990)
    (op : Op w 990) (h : QT t op) : QT t (guardOp D Cm Sm r op) := by
  intro x nx hq
  cases op with
  | read a nx' => simp only [guardOp] at hq; split_ifs at hq <;> cases hq
  | write a v nx' => simp only [guardOp] at hq; split_ifs at hq <;> cases hq
  | sample m hm nx' => simp only [guardOp] at hq; cases hq
  | query x' nx' =>
    simp only [guardOp] at hq
    injection hq with hx
    subst hx; exact h x' nx' rfl
  | halt => simp only [guardOp] at hq; cases hq
def MQ (t : ℕ) (M : Machine w 960) : Prop :=
  ∀ ri x nx, M.step ri = .query x nx → x 2 = wd w t
theorem qt_call (t : ℕ) (c : CallS w) (hc : MQ t c.M) (r : Regs w 990) : QT t (callOp c r) := by
  intro x nx hq
  unfold callOp at hq
  split at hq
  · cases hq
  · split_ifs at hq <;> cases hq
  · split_ifs at hq <;> cases hq
  · cases hq
  · rename_i x' nx' hs
    injection hq with hx
    subst hx; exact hc _ x' nx' hs
theorem mq_embed (t : ℕ) (c : Circ w) : MQ t (embedR c) :=
  fun ri x nx h => absurd h (embedR_noq c ri x nx)
theorem mq_within {t : ℕ} (ht : t < 2 ^ w) {M : Machine w 960} {b k : ℕ}
    (h : QueriesWithin M t b k) : MQ t M := by
  intro ri x nx hq
  have := (h ri x nx hq).1
  apply Fin.ext
  simp only [wd, Word.ofNat]
  rw [Nat.mod_eq_of_lt ht]; exact this
theorem queriesWithin_gM (o : OG w) {τ : ℕ} (hτ : τ < 2 ^ w) (hq : o.e.g.q.tau = τ)
    (hp : o.p.tau = o.e.g.q.tau)
    (h1 : MQ τ o.p.MP) (h2 : MQ τ o.p.MB) (h3 : MQ τ o.p.MC) (h4 : MQ τ o.e.g.MP)
    (h5 : MQ τ o.e.g.MB) (h6 : MQ τ o.e.g.MC) :
    QueriesWithin (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) τ 0 (2 ^ w) := by
  intro r x nx hst
  have hx : x 2 = wd w τ := by
    unfold gM callM at hst
    simp only at hst
    split at hst
    · rw [← hq]
      exact qt_guard _ _ _ _ r _ (qt_ctlO o hp r) x nx hst
    · rename_i c hc
      have hM : MQ τ c.M := by
        rcases PO_M o r c hc with e | e | e | e | e | e | ⟨cc, e⟩ <;> rw [e]
        · exact h1
        · exact h2
        · exact h3
        · exact h4
        · exact h5
        · exact h6
        · exact mq_embed τ cc
      exact qt_call τ c hM r x nx hst
  refine ⟨?_, Nat.zero_le _, by simp⟩
  rw [hx]; simp only [wd, Word.ofNat]; exact Nat.mod_eq_of_lt hτ
end CombX.R2QW
end
section
set_option autoImplicit false
namespace CombX.CostG
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.Call CombX.Ctl CombX.Look CombX.OutM
variable {w : ℕ}
def Inv (r : Regs w 990) : Prop := dn r = true ∧ cnt r = 0
theorem setIn_hi (r : Regs w 990) (x : Fin 3 → Word w) (i : Fin (990 + 3)) (hi : 3 ≤ i.val) :
    setIn r x i = r i := by
  simp only [setIn]; rw [dif_neg (by omega)]
theorem wd2_ne1 (hw : 16 ≤ w) : wd w 2 ≠ wd w 1 := wd_ne hw (by norm_num) (by norm_num) (by norm_num)
theorem zero_ne (hw : 16 ≤ w) (c : ℕ) (hc : 0 < c) (hc' : c < 65536) : Word.zero w ≠ wd w c := by
  rw [← wd_zero']; exact wd_ne hw (by norm_num) hc' (by omega)
theorem lookups_support {n m₁ m₂ : ℕ} (M : Machine w 990) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) (Lt Sp : ℕ)
    (hL : ∀ r m q, Inv r → ∀ y ∈ (M.run O fuel (setIn r (lookupCmdX S₁ S₂ q)) m).support,
      y = none ∨ ∃ r' m' t, y = some (r', m', t) ∧ Inv r' ∧ t.length ≤ Lt ∧ ∀ e ∈ t, e.2 < Sp) :
    ∀ T r m h, Inv r → ∀ y ∈ (realLookupsX M fuel O a S₁ S₂ T r m h).support,
      y = none ∨ ∃ r' m' L, y = some (r', m', h ++ L) ∧ Inv r' ∧
        ∀ p ∈ L, p.2.length ≤ Lt ∧ ∀ e ∈ p.2, e.2 < Sp := by
  intro T
  induction T with
  | zero =>
    intro r m h hr y hy
    simp only [realLookupsX, PMF.support_pure, Set.mem_singleton_iff] at hy
    exact Or.inr ⟨r, m, [], by simp [hy], hr, by simp⟩
  | succ T ih =>
    intro r m h hr y hy
    simp only [realLookupsX, PMF.mem_support_bind_iff] at hy
    obtain ⟨z, hz, hy⟩ := hy
    rcases hL r m _ hr z hz with rfl | ⟨r1, m1, t1, rfl, hr1, ht1, hs1⟩
    · simp at hy; exact Or.inl hy
    rcases ih r1 m1 _ hr1 y hy with h0 | ⟨r', m', L, rfl, hr', hLt⟩
    · exact Or.inl h0
    · refine Or.inr ⟨r', m', (combAnswer S₁ S₂ (a.next h) (answer r1), t1) :: L, by simp, hr', ?_⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨ht1, hs1⟩
      · exact hLt p hp
theorem costX_of_guard (o : OG w) (hk : OGOK o) {n m₁ m₂ : ℕ} (fuel : ℕ) (Cb Cl Ce : ℝ) (Sp : ℕ)
    (hb : (o.Cb : ℝ) ≤ Cb) (hl : (o.Cl : ℝ) ≤ Cl) (he : (o.Ce : ℝ) ≤ Ce) (hs : o.Sm ≤ Sp) :
    HTCostX n m₁ m₂ (gM (PO o) dn (cmOf o) o.Sm (ctlO o)) fuel Cb Cl Ce Sp := by
  have hG := guardOK o hk
  have hw := hk.hw
  set M := gM (PO o) dn (cmOf o) o.Sm (ctlO o) with hM
  have run_ok : ∀ (O : Oracle w) (s : Regs w 990) (m : Mem w) (C : ℕ), dn s = false →
      cnt s = 0 → cmOf o s = C → ∀ y ∈ (M.run O fuel s m).support,
        y = none ∨ ∃ r' m' t, y = some (r', m', t) ∧ Inv r' ∧ t.length ≤ C ∧ ∀ e ∈ t, e.2 < Sp := by
    intro O s m C hd hc hC y hy
    rcases y with _ | ⟨r', m', t⟩
    · exact Or.inl rfl
    · obtain ⟨h1, h2, h3, h4⟩ := cost_guard hG O fuel s m r' m' t hy hd (by rw [hc]; exact Nat.zero_le _)
      refine Or.inr ⟨r', m', t, rfl, ⟨h3, h4⟩, ?_, fun e he' => lt_of_lt_of_le (h2 e he') hs⟩
      rw [hc, hC] at h1; omega
  have z4 : Word.zero w ≠ wd w 4 := zero_ne hw 4 (by norm_num) (by norm_num)
  have z1 : Word.zero w ≠ wd w 1 := zero_ne hw 1 (by norm_num) (by norm_num)
  have z2 : Word.zero w ≠ wd w 2 := zero_ne hw 2 (by norm_num) (by norm_num)
  have startB : ∀ O m, ∀ y ∈ (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) m).support,
      y = none ∨ ∃ r' m' t, y = some (r', m', t) ∧ Inv r' ∧ t.length ≤ o.Cb ∧
        ∀ e ∈ t, e.2 < Sp := by
    intro O m
    set s : Regs w 990 := setIn (fun _ => Word.zero w) buildCmd
    have hs0 : ∀ i : Fin (990 + 3), s i = Word.zero w := fun i => by
      simp only [s, setIn, buildCmd]; split_ifs <;> rfl
    have hp : pcv s = 0 := by unfold pcv; rw [hs0]; rfl
    refine run_ok O s m o.Cb ?_ ?_ ?_
    · simp [dn, hp, hs0, z4]
    · unfold cnt; rw [hs0, hs0]; simp [Word.zero]
    · simp [cmOf, hp, hs0, z1, z2]
  have startL : ∀ O {m₁ m₂ : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) r m q, Inv r →
      ∀ y ∈ (M.run O fuel (setIn r (lookupCmdX S₁ S₂ q)) m).support,
        y = none ∨ ∃ r' m' t, y = some (r', m', t) ∧ Inv r' ∧ t.length ≤ o.Cl ∧
          ∀ e ∈ t, e.2 < Sp := by
    intro O m₁ m₂ S₁ S₂ r m q hr
    obtain ⟨hp, hd, h0, -, -, hc, -, -⟩ := start_state hw S₁ S₂ q r (dn_pcv r hr.1)
    refine run_ok O _ m o.Cl hd (by rw [hc]; exact hr.2) ?_
    simp [cmOf, hp, h0]
  have startE : ∀ O r m, Inv r → ∀ y ∈ (M.run O fuel (setIn r extractCmd) m).support,
      y = none ∨ ∃ r' m' t, y = some (r', m', t) ∧ Inv r' ∧ t.length ≤ o.Ce ∧
        ∀ e ∈ t, e.2 < Sp := by
    intro O r m hr
    set s := setIn r extractCmd
    have e3 : ∀ i : Fin (990 + 3), 3 ≤ i.val → s i = r i := fun i hi => setIn_hi r _ i hi
    have hp : pcv s = 0 := by unfold pcv; rw [e3 pcR (by simp [pcR])]; exact dn_pcv r hr.1
    have s0 : s 0 = wd w 2 := rfl
    have s2 : s 2 = Word.zero w := rfl
    refine run_ok O s m o.Ce ?_ ?_ ?_
    · simp [dn, hp, s2, z4]
    · unfold cnt; rw [e3 iHi (by simp [iHi]), e3 iLo (by simp [iLo])]; exact hr.2
    · simp [cmOf, hp, s0, wd2_ne1 hw]
  intro O a T π x hx
  simp only [realWithX, PMF.mem_support_bind_iff] at hx
  obtain ⟨y1, hy1, hx⟩ := hx
  rcases startB O _ y1 hy1 with rfl | ⟨r1, m1, tb, rfl, hr1, htb, hsb⟩
  · simp at hx
  simp only [PMF.mem_support_bind_iff] at hx
  obtain ⟨y, hy, hx⟩ := hx
  rcases lookups_support M fuel O a _ _ o.Cl Sp (fun r m q hr => startL O _ _ r m q hr) T r1 m1 []
    hr1 y hy with rfl | ⟨r2, m2, L, rfl, hr2, hLt⟩
  · simp at hx
  simp only [PMF.support_map, Set.mem_image] at hx
  obtain ⟨z, hz, hzx⟩ := hx
  rcases startE O r2 m2 hr2 z hz with rfl | ⟨r3, m3, te, rfl, -, hte, hse⟩
  · simp at hzx
  simp only [Option.some.injEq] at hzx
  subst hzx
  try simp only [List.nil_append] at hLt
  refine ⟨le_trans (by exact_mod_cast htb) hb, fun p hp => le_trans (by exact_mod_cast (hLt p hp).1) hl,
    le_trans (by exact_mod_cast hte) he, ?_⟩
  intro e he'
  simp only [List.nil_append, List.mem_append, List.mem_flatMap] at he'
  rcases he' with (h | ⟨p, hp, h⟩) | h
  · exact hsb e h
  · exact (hLt p hp).2 e h
  · exact hse e h
end CombX.CostG
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombX.R2Inst
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.Ctl OblivRAMLib2.Retag CombX.R2Q CombX.R2QW
variable {w : ℕ}
section all
variable (d : Inp w)
  {jP sP : ℕ}
  {RepP : Oracle w → (Fin (d.n - d.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (d.n - d.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (d.n - d.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  {jB s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin d.μ) → Equiv.Perm Λ}
  {lay : (Fin d.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin d.μ)}
  {stp : (Fin d.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin d.mb → Option (Fin d.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin d.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin d.μ)) → (Fin d.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {teB : Trace} {LTB : OblivHTSpec.Bins jB → Trace}
  {jC sC : ℕ} {RepC : Oracle w → (Fin (d.B * d.mb) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (d.B * d.mb) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (d.B * d.mb))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
theorem q_facts (hw : 16 ≤ w) (hτ : d.τ < 2 ^ w) {M : Machine w 960} {b : ℕ} (hb : 2 ≤ b)
    (h : QueriesWithin M d.τ b 2) : NoQ1 M ∧ MQ d.τ M :=
  ⟨noQ1_of_within (by omega) hb h, mq_within hτ h⟩
end all
end CombX.R2Inst
end
section
set_option autoImplicit false
namespace CombX.SpecRetag
open OblivRAM OblivHT OblivHT2 OblivRAMLib2.Retag
variable {w n K : ℕ}
theorem cuckoo_retag (g : (Fin 3 → Word w) → (Fin 3 → Word w)) {M : Machine w K}
    {Hk : Oracle w → Oracle w} {fuel j m s : ℕ}
    {Rep : Oracle w → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {St : (Fin n → Option (OblivHTSpec.Bins j)) → Finset (Fin n)}
    {tb te : Trace} {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.CuckooSpec M Hk fuel j m s Rep St tb te LT) :
    OblivHTSpec.CuckooSpec (retag g M) (fun O => Hk (O ∘ g)) fuel j m s (fun O => Rep (O ∘ g))
      St tb te LT where
  equiv := S.equiv
  stash O I hI hG := S.stash (O ∘ g) I hI hG
  build O I π hI hG := by
    obtain ⟨μ, h1, h2⟩ := S.build (O ∘ g) I π hI hG
    exact ⟨μ, by rw [run_retag]; exact h1, h2⟩
  lookup O X r m k c hc hR := by
    obtain ⟨r', m', h1, h2⟩ := S.lookup (O ∘ g) X r m k c hc hR
    exact ⟨r', m', by rw [run_retag]; exact h1, h2⟩
  lookupNone O X r m hR := by
    obtain ⟨f, h1, h2⟩ := S.lookupNone (O ∘ g) X r m hR
    exact ⟨f, by rw [run_retag]; exact h1, h2⟩
  extract O X r m hR := by
    obtain ⟨r', m', h1, h2⟩ := S.extract (O ∘ g) X r m hR
    exact ⟨r', m', by rw [run_retag]; exact h1, h2⟩
  regs O X r m hR := S.regs (O ∘ g) X r m hR
theorem bin_retag (g : (Fin 3 → Word w) → (Fin 3 → Word w)) {M : Machine w K}
    {Hk : Oracle w → Oracle w} {fuel j m s L : ℕ}
    {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ] {act : Equiv.Perm (Fin n) → Equiv.Perm Λ}
    {lay : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin L → Option (Fin n)}
    {stp : (Fin n → Option (OblivHTSpec.Bins j)) → Λ → Fin m → Option (Fin n)}
    {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
    {θ' : (Fin L → Bool) → Z → Fin n → Option (Fin L)}
    {Rep : Oracle w → (Fin L → Option (Fin n)) → (Fin n → Elem w) → Regs w K → Mem w → Prop}
    {te : Trace} {LT : OblivHTSpec.Bins j → Trace}
    (S : OblivHTSpec.BinSpec M Hk fuel j m s L Λ act lay stp ν Z κE θ' Rep te LT) :
    OblivHTSpec.BinSpec (retag g M) (fun O => Hk (O ∘ g)) fuel j m s L Λ act lay stp ν Z κE θ'
      (fun O => Rep (O ∘ g)) te LT where
  valid := S.valid
  equiv := S.equiv
  theta := S.theta
  build O I hI hG := by
    obtain ⟨μ, h1, h2⟩ := S.build (O ∘ g) I hI hG
    refine ⟨μ, ?_, h2⟩
    simp only [run_retag]; exact h1
  stashEnc O I hI hG π r mem t h := by
    rw [run_retag] at h
    exact S.stashEnc (O ∘ g) I hI hG π r mem t h
  lookup O ℓ X r m k hR := by
    obtain ⟨r', m', h1, h2⟩ := S.lookup (O ∘ g) ℓ X r m k hR
    exact ⟨r', m', by rw [run_retag]; exact h1, h2⟩
  lookupNone O ℓ X r m hR := by
    obtain ⟨f, h1, h2⟩ := S.lookupNone (O ∘ g) ℓ X r m hR
    exact ⟨f, by rw [run_retag]; exact h1, h2⟩
  extract O ℓ X r m hR := by
    obtain ⟨f, h1, h2⟩ := S.extract (O ∘ g) ℓ X r m hR
    exact ⟨f, by rw [run_retag]; exact h1, h2⟩
  regs O ℓ X r m hR := S.regs (O ∘ g) ℓ X r m hR
end CombX.SpecRetag
end
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w n K K' : ℕ}
def shH (A D : ℕ) (h : LHist w) : LHist w := h.map fun p => (p.1, shT A D p.2)
def ushH (A D : ℕ) (h : LHist w) : LHist w := h.map fun p => (p.1, ushT A D p.2)
theorem ushH_shH (A D : ℕ) (h : LHist w) : ushH A D (shH A D h) = h := by
  unfold ushH shH; rw [List.map_map]
  conv_rhs => rw [← List.map_id h]
  exact List.map_congr_left fun e _ => by simp [ushT_shT]
theorem shH_length (A D : ℕ) (h : LHist w) : (shH A D h).length = h.length := by simp [shH]
theorem shH_append (A D : ℕ) (h h' : LHist w) : shH A D (h ++ h') = shH A D h ++ shH A D h' := by
  simp [shH]
theorem shH_take (A D : ℕ) (h : LHist w) (i : ℕ) : shH A D (h.take i) = (shH A D h).take i := by
  simp [shH, List.map_take]
def advIn (A D : ℕ) (a : OblivHT.Adversary w n) : OblivHT.Adversary w n :=
  ⟨a.input, fun h => a.next (shH A D h)⟩
theorem queried_advIn (A D : ℕ) (a : OblivHT.Adversary w n) (h : LHist w) :
    queried (advIn A D a) h = queried a (shH A D h) := by
  unfold queried; rw [shH_length]
  refine List.map_congr_left fun i _ => ?_
  simp only [advIn, shH_take]
theorem valid_advIn (A D : ℕ) (a : OblivHT.Adversary w n) (ha : Valid a) : Valid (advIn A D a) :=
  ⟨ha.1, fun h k hk => by rw [queried_advIn]; exact ha.2 _ k hk⟩
theorem findKey_eq_none_of {m : ℕ} (S : Fin m → Elem w) (hS : ∀ i, S i = none) (k : Word w) :
    findKey S k = none := by
  unfold findKey; rw [dif_neg]; rintro ⟨i, v, h⟩; rw [hS i] at h; cases h
theorem lookupCmdX_congr2 {m₁ m₂ m₂' : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (S₂' : Fin m₂' → Elem w) (h₂ : ∀ k, findKey S₂ k = none) (h₂' : ∀ k, findKey S₂' k = none)
    (q : Option (Word w)) : lookupCmdX S₁ S₂ q = lookupCmdX S₁ S₂' q := by
  cases q with
  | none => rfl
  | some k => simp only [lookupCmdX, h₂, h₂', Option.isSome_none]
theorem combAnswer_congr2 {m₁ m₂ m₂' : ℕ} (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (S₂' : Fin m₂' → Elem w) (h₂ : ∀ k, findKey S₂ k = none) (h₂' : ∀ k, findKey S₂' k = none)
    (q x : Option (Word w)) : combAnswer S₁ S₂ q x = combAnswer S₁ S₂' q x := by
  cases q with
  | none => rfl
  | some k => simp only [combAnswer, h₂, h₂']
theorem advIn_next (A D : ℕ) (a : OblivHT.Adversary w n) (h : LHist w) :
    (advIn A D a).next h = a.next (shH A D h) := rfl
theorem fin0_fun {β : Type*} (f g : Fin 0 → β) : f = g := funext fun i => i.elim0
theorem mg_mg (A D : ℕ) (mem' m m2 : Mem w) : mg A D (mg A D mem' m) m2 = mg A D mem' m2 := by
  funext a; simp only [mg]; split_ifs <;> first | rfl | omega
variable (hK : K ≤ K')
theorem ext_setIn (r' : Regs w K') (c : Fin 3 → Word w) (r : Regs w K) :
    ext (setIn r' c) r = ext r' r := by
  funext i; simp only [ext, setIn]; split_ifs <;> first | rfl | omega
theorem lookupsX_wrap {m₁ m₂ : ℕ} (A D : ℕ) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w)
    (h₂ : ∀ k, findKey S₂ k = none) :
    ∀ T (r' : Regs w K') (mem' : Mem w) (h : LHist w),
      realLookupsX (wrapM hK A D M) fuel O a S₁ S₂ T r' mem' (shH A D h) =
        (realLookupsX M fuel O (advIn A D a) S₁ (fun i : Fin 0 => i.elim0) T (rd hK r')
          (mem' ∘ sh A D) h).map
          (Option.map fun x => (ext r' x.1, mg A D mem' x.2.1, shH A D x.2.2)) := by
  have h0 : ∀ k, findKey (fun i : Fin 0 => (i.elim0 : Elem w)) k = none := fun k =>
    findKey_eq_none_of _ (fun i => i.elim0) k
  intro T
  induction T with
  | zero =>
    intro r' mem' h; simp only [realLookupsX]; rw [PMF.pure_map]
    simp only [Option.map_some, ext_rd hK, mg_self]
  | succ T ih =>
    intro r' mem' h
    simp only [realLookupsX]
    rw [run_wrapM hK, rd_setIn, PMF.bind_map, PMF.map_bind]
    rw [lookupCmdX_congr2 S₁ S₂ (fun i : Fin 0 => (i.elim0 : Elem w)) h₂ h0, advIn_next]
    congr 1; funext x
    rcases x with _ | ⟨r, m, t⟩
    · simp [outF, PMF.pure_map]
    · simp only [Function.comp_apply, outF, Option.map_some]
      rw [answer_ext, combAnswer_congr2 S₁ S₂ (fun i : Fin 0 => (i.elim0 : Elem w)) h₂ h0]
      have e1 : shH A D h ++ [(combAnswer S₁ (fun i : Fin 0 => (i.elim0 : Elem w))
          (a.next (shH A D h)) (answer r), shT A D t)] =
          shH A D (h ++ [(combAnswer S₁ (fun i : Fin 0 => (i.elim0 : Elem w))
            (a.next (shH A D h)) (answer r), t)]) := by
        rw [shH_append]; rfl
      rw [e1, ih, rd_ext, mg_comp]
      congr 1; funext y
      rcases y with _ | ⟨r2, m2, h2⟩
      · rfl
      · simp only [Option.map_some, ext_ext, mg_mg, ext_setIn]
def gO (A D m₁ m₂ : ℕ) : OutcomeX w n m₁ 0 → OutcomeX w n m₁ m₂ := fun x =>
  (shT A D x.1, x.2.1, fun _ => none, shH A D x.2.2.2.1, x.2.2.2.2.1, shT A D x.2.2.2.2.2)
theorem loadArr_comp_sh (A D : ℕ) (hA : 3 * n ≤ A) (J : Fin n → Elem w) :
    loadArr J ∘ sh A D = loadArr J := by
  funext a; simp only [Function.comp, sh]
  split_ifs with h
  · rfl
  · simp only [loadArr]; rw [dif_neg (by omega), dif_neg (by omega)]
theorem readArrAt_mg (A D base m : ℕ) (hA : base + 3 * m ≤ A) (mem' mm : Mem w) :
    readArrAt base m (mg A D mem' mm) = readArrAt base m mm := by
  funext i; simp only [readArrAt]; congr 1; funext j
  simp only [mg]; rw [if_pos (by have := i.isLt; have := j.isLt; omega)]
theorem readArr_mg (A D : ℕ) (hA : 3 * n ≤ A) (mem' mm : Mem w) :
    readArr n (mg A D mem' mm) = readArr n mm := by
  funext i; simp only [readArr]; congr 1; funext j
  simp only [mg]; rw [if_pos (by have := i.isLt; have := j.isLt; omega)]
theorem readArrAt_mid (hw : 1 ≤ w) (A D m : ℕ) (hA : 3 * n ≤ A) (hD : 3 * m ≤ D) (J : Fin n → Elem w)
    (mm : Mem w) : readArrAt A m (mg A D (loadArr J) mm) = fun _ => none := by
  funext i; simp only [readArrAt, mg]
  have hi := i.isLt
  have hz : ∀ j : Fin 3, (if A + 3 * (i : ℕ) + (j : ℕ) < A then mm (A + 3 * i + j)
      else if A + 3 * (i : ℕ) + (j : ℕ) < A + D then loadArr J (A + 3 * i + j)
      else mm (A + 3 * i + j - D)) = Word.zero w := by
    intro j; have := j.isLt
    rw [if_neg (by omega), if_pos (by omega)]
    simp only [loadArr]; rw [dif_neg (by omega)]
  simp only [hz, decElem]
  rw [if_neg]
  intro e
  have := congrArg Fin.val e
  simp only [Word.zero, Word.ofNat] at this
  have h2 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  rw [Nat.mod_eq_of_lt h2] at this
  omega
theorem realWithX_wrap (hw : 1 ≤ w) {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (a : OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    realWithX m₁ m₂ (wrapM hK (3 * n + 3 * m₁) (3 * m₂) M) fuel O a T π =
      (realWithX m₁ 0 M fuel O (advIn (3 * n + 3 * m₁) (3 * m₂) a) T π).map
        (Option.map (gO (3 * n + 3 * m₁) (3 * m₂) m₁ m₂)) := by
  set A := 3 * n + 3 * m₁ with hA
  set D := 3 * m₂ with hD
  unfold realWithX
  rw [run_wrapM hK, rd_setIn, PMF.bind_map, PMF.map_bind, loadArr_comp_sh A D (by omega)]
  have hz : rd hK (fun _ : Fin (K' + 3) => Word.zero w) = fun _ => Word.zero w := rfl
  rw [hz]
  congr 1; funext x
  rcases x with _ | ⟨r1, m1, tb⟩
  · simp [outF, PMF.pure_map]
  · simp only [Function.comp_apply, outF, Option.map_some]
    have hS₂ := readArrAt_mid (n := n) hw A D m₂ (by omega) (by omega) (a.input ∘ π) m1
    have h₂ : ∀ k, findKey (readArrAt (3 * n + 3 * m₁) m₂ (mg A D (loadArr (a.input ∘ π)) m1)) k
        = none := fun k => by
      rw [hS₂]; exact findKey_eq_none_of _ (fun _ => rfl) k
    have hS₁ := readArrAt_mg A D (3 * n) m₁ (by omega) (loadArr (a.input ∘ π)) m1
    rw [show ([] : LHist w) = shH A D [] from rfl, hS₁, lookupsX_wrap hK A D M fuel O a _ _ h₂,
      rd_ext, mg_comp, PMF.bind_map, PMF.map_bind,
      fin0_fun (readArrAt (3 * n + 3 * m₁) 0 m1) (fun i : Fin 0 => (i.elim0 : Elem w))]
    congr 1; funext y
    rcases y with _ | ⟨r2, m2, h⟩
    · simp [PMF.pure_map]
    · simp only [Function.comp_apply, Option.map_some]
      rw [run_wrapM hK, rd_setIn, rd_ext, mg_comp, PMF.map_comp, PMF.map_comp]
      congr 1; funext z
      rcases z with _ | ⟨r3, m3, te⟩
      · rfl
      · simp only [Function.comp_apply, outF, Option.map_some, gO]
        rw [readArr_mg A D (by omega), hS₂]
theorem realExpX_wrap (hw : 1 ≤ w) {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ)
    (a : OblivHT.Adversary w n) (T : ℕ) :
    realExpX m₁ m₂ (wrapM hK (3 * n + 3 * m₁) (3 * m₂) M) fuel a T =
      (realExpX m₁ 0 M fuel (advIn (3 * n + 3 * m₁) (3 * m₂) a) T).map
        (Option.map (gO (3 * n + 3 * m₁) (3 * m₂) m₁ m₂)) := by
  unfold realExpX
  simp only [PMF.map_bind, realWithX_wrap hK hw]
end CombX.Wrap
end
section
set_option autoImplicit false
namespace CombX.Wrap
open OblivRAM OblivHT OblivHT2
variable {w n K K' : ℕ}
theorem close_map' {α β : Type*} {p q : PMF α} {ε : ℝ} (f : α → β) (h : Close p q ε) :
    Close (p.map f) (q.map f) ε := by
  intro E
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  exact h _
theorem getD_map_shT (A D : ℕ) : ∀ (l : List Trace) (i : ℕ),
    (l.map (shT A D)).getD i [] = shT A D (l.getD i [])
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => getD_map_shT A D l i
theorem idealLookups_sh (A D : ℕ) (a : OblivHT.Adversary w n) (S : ℕ → Trace) :
    ∀ T (h : LHist w), idealLookups a (fun i => shT A D (S i)) T (shH A D h) =
      shH A D (idealLookups (advIn A D a) S T h) := by
  intro T
  induction T with
  | zero => intro h; rfl
  | succ T ih =>
    intro h
    simp only [idealLookups]
    rw [← ih]
    congr 1
    rw [shH_append, shH_length]; rfl
noncomputable def SimW (Sim : ℕ → PMF (List Trace)) (A D : ℕ) : ℕ → PMF (List Trace) :=
  fun T => (Sim T).map (List.map (shT A D))
noncomputable def kapW {m₁ m₂ : ℕ} (κ : StashKernel w n m₁ 0) (A D : ℕ) : StashKernel w n m₁ m₂ :=
  fun I Q tb h => (κ I Q (ushT A D tb) (ushH A D h)).map fun f => (f.1, fun _ => none)
theorem kapW_ok {m₁ m₂ : ℕ} (κ : StashKernel w n m₁ 0) (hκ : KernelOK κ) (A D : ℕ) :
    KernelOK (kapW (m₂ := m₂) κ A D) := by
  intro I Q tb h f hf
  simp only [kapW, PMF.support_map, Set.mem_image] at hf
  obtain ⟨g, hg, rfl⟩ := hf
  obtain ⟨h1, -, -, h4, -⟩ := hκ I Q _ _ g hg
  refine ⟨h1, ?_, ?_, h4, ?_⟩ <;> intros <;> simp_all
theorem placed_none {m : ℕ} (i : Fin n) : Placed (fun _ : Fin m => (none : Option (Fin n))) i ↔ False :=
  ⟨fun ⟨_, hp⟩ => by simp at hp, False.elim⟩
theorem placed_fin0 (f : Fin 0 → Option (Fin n)) (i : Fin n) : Placed f i ↔ False :=
  ⟨fun ⟨p, _⟩ => p.elim0, False.elim⟩
theorem advIn_input (A D : ℕ) (a : OblivHT.Adversary w n) : (advIn A D a).input = a.input := rfl
theorem flat_shH (A D : ℕ) : ∀ h : LHist w,
    (shH A D h).flatMap (fun p => p.2) = shT A D (h.flatMap fun p => p.2)
  | [] => rfl
  | p :: h => by
    have ih := flat_shH A D h
    simp only [shH, List.map_cons, List.flatMap_cons] at *
    rw [ih]; simp [shT]
theorem mem_shT (A D : ℕ) (t : Trace) (e : Bool × ℕ) (he : e ∈ shT A D t) :
    ∃ e' ∈ t, e.2 = sh A D e'.2 := by
  simp only [shT, List.mem_map] at he
  obtain ⟨e', h1, rfl⟩ := he
  exact ⟨e', h1, rfl⟩
theorem bindE {α β : Type*} (p : PMF α) (G : α → PMF β) (E : PMF β) (h : ∀ a, G a = E) :
    p.bind G = E := by
  have : G = fun _ => E := funext h
  rw [this, PMF.bind_const]
theorem idealExpX_wrap {m₁ m₂ : ℕ} (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ 0)
    (A D : ℕ) (a : OblivHT.Adversary w n) (T : ℕ) :
    idealExpX m₁ m₂ (SimW Sim A D) (kapW κ A D) a T =
      (idealExpX m₁ 0 Sim κ (advIn A D a) T).map (Option.map (gO A D m₁ m₂)) := by
  classical
  unfold idealExpX SimW
  rw [PMF.bind_map, PMF.map_bind]
  congr 1; funext S
  simp only [Function.comp_apply, getD_map_shT]
  have hL := idealLookups_sh A D a (fun i => S.getD i []) T []
  simp only [show shH A D ([] : LHist w) = [] from rfl] at hL
  rw [hL, ← queried_advIn]
  simp only [kapW, ushT_shT, ushH_shH]
  rw [PMF.bind_map, PMF.map_bind]
  congr 1; funext f
  simp only [Function.comp_apply, advIn_input]
  rw [PMF.map_bind]
  congr 1; funext σ₁
  rw [PMF.map_bind]
  set E : PMF (Option (OutcomeX w n m₁ m₂)) :=
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun σ : Equiv.Perm (Fin n) =>
      some (shT A D (S.getD 0 []), placeArr a.input f.1 ∘ ⇑σ₁, fun _ => none,
        shH A D (idealLookups (advIn A D a) (fun i => S.getD i []) T []),
        (fun i => if Placed f.1 i then none
          else unvisited a.input (queried (advIn A D a)
            (idealLookups (advIn A D a) (fun i => S.getD i []) T [])) i) ∘ ⇑σ,
        shT A D (S.getD (T + 1) [])) with hE
  have hl : ∀ σ₂ : Equiv.Perm (Fin m₂), ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
      fun σ : Equiv.Perm (Fin n) =>
        (some (shT A D (S.getD 0 []), placeArr a.input f.1 ∘ ⇑σ₁,
          placeArr a.input (fun _ : Fin m₂ => (none : Option (Fin n))) ∘ ⇑σ₂,
          shH A D (idealLookups (advIn A D a) (fun i => S.getD i []) T []),
          (fun i => if Placed f.1 i ∨ Placed (fun _ : Fin m₂ => (none : Option (Fin n))) i then none
            else unvisited a.input (queried (advIn A D a)
              (idealLookups (advIn A D a) (fun i => S.getD i []) T [])) i) ∘ ⇑σ,
          shT A D (S.getD (T + 1) [])) : Option (OutcomeX w n m₁ m₂))) = E := by
    intro σ₂
    rw [hE]; congr 1; funext σ
    simp only [placed_none, or_false]
    rfl
  have hr : ∀ σ₂ : Equiv.Perm (Fin 0), ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
      fun σ : Equiv.Perm (Fin n) =>
        (some (S.getD 0 [], placeArr a.input f.1 ∘ ⇑σ₁, placeArr a.input f.2 ∘ ⇑σ₂,
          idealLookups (advIn A D a) (fun i => S.getD i []) T [],
          (fun i => if Placed f.1 i ∨ Placed f.2 i then none
            else unvisited a.input (queried (advIn A D a)
              (idealLookups (advIn A D a) (fun i => S.getD i []) T [])) i) ∘ ⇑σ,
          S.getD (T + 1) []) : Option (OutcomeX w n m₁ 0))).map (Option.map (gO A D m₁ m₂)) = E := by
    intro σ₂
    rw [hE, PMF.map_comp]; congr 1; funext σ
    simp only [Function.comp_apply, Option.map_some, gO, placed_fin0, or_false]
  exact (bindE _ _ E hl).trans (bindE _ _ E hr).symm
theorem secureX_wrap (hK : K ≤ K') (hw : 1 ≤ w) {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (ε : ℝ)
    (h : HTSecureX n m₁ 0 M fuel ε) :
    HTSecureX n m₁ m₂ (wrapM hK (3 * n + 3 * m₁) (3 * m₂) M) fuel ε := by
  obtain ⟨Sim, κ, hκ, hS⟩ := h
  refine ⟨SimW Sim (3 * n + 3 * m₁) (3 * m₂), kapW κ (3 * n + 3 * m₁) (3 * m₂),
    kapW_ok κ hκ _ _, fun a T ha => ?_⟩
  rw [realExpX_wrap hK hw, idealExpX_wrap]
  exact close_map' _ (hS _ T (valid_advIn _ _ a ha))
theorem costX_wrap (hK : K ≤ K') (hw : 1 ≤ w) {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ)
    (Cb Cl Ce : ℝ) (Sp : ℕ) (h : HTCostX n m₁ 0 M fuel Cb Cl Ce Sp) :
    HTCostX n m₁ m₂ (wrapM hK (3 * n + 3 * m₁) (3 * m₂) M) fuel Cb Cl Ce (Sp + 3 * m₂) := by
  intro O a T π x hx
  rw [realWithX_wrap hK hw, PMF.support_map] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rcases y with _ | y
  · cases hyx
  · simp only [Option.map_some, Option.some.injEq] at hyx
    subst hyx
    obtain ⟨c1, c2, c3, c4⟩ := h O _ T π y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [gO, shT_length]; exact c1
    · intro p hp
      simp only [gO, shH, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      simp only [shT_length]; exact c2 q hq
    · simp only [gO, shT_length]; exact c3
    · intro e he
      have hh : (gO (n := n) (3 * n + 3 * m₁) (3 * m₂) m₁ m₂ y).1 ++
          (gO (n := n) (3 * n + 3 * m₁) (3 * m₂) m₁ m₂ y).2.2.2.1.flatMap (fun p => p.2) ++
          (gO (n := n) (3 * n + 3 * m₁) (3 * m₂) m₁ m₂ y).2.2.2.2.2 =
          shT (3 * n + 3 * m₁) (3 * m₂) (y.1 ++ y.2.2.2.1.flatMap (fun p => p.2) ++ y.2.2.2.2.2) := by
        simp only [gO, flat_shH]; simp [shT]
      rw [hh] at he
      obtain ⟨e', he', hee⟩ := mem_shT _ _ _ e he
      rw [hee]; exact sh_lt _ _ _ _ (c4 e' he')
end CombX.Wrap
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
open OblivRAMLib2.ScanHT2 hiding finL
variable {w : ℕ}
def iQ : Fin (960 + 3) := 13
def mtc (r : Rg w) : Prop := r iV0 = one w ∧ r iV1 = r 1 ∧ r iQ = one w
instance instFlatC12 (r : Rg w) : Decidable (mtc r) := by unfold mtc; infer_instance
end OblivRAMLib2.CLook4
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3
variable {w K : ℕ}
def wd (w a : ℕ) : Word w := Word.ofNat w a
def sc : Fin (960 + 3) := 25
def sk : Fin (960 + 3) := 26
def sph : Fin (960 + 3) := 27
def sb : Fin (960 + 3) := 28
end OblivRAMLib2.CkxM
end
section
set_option autoImplicit false
namespace OblivRAMLib2.CkxM
open OblivRAM OblivHT OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.ScanHT2 OblivRAMLib2.Embed3
variable {w : ℕ}
def sE (m : ℕ) (r : Rg w) : Rg w := fun i =>
  if i = 0 then wd w 6 else if i = sc ∨ i = sb then Word.zero w else if i = sk then wd w m
  else if i = sph then Word.zero w else r i
end OblivRAMLib2.CkxM
end
section
set_option autoImplicit false
namespace OblivRAMLib2.Lift
open OblivRAM OblivHT OblivHT2 OblivRAMLib
variable {w n K : ℕ}
noncomputable def kap0 (m₁ m₂ : ℕ) : StashKernel w n m₁ m₂ := fun _ _ _ _ => PMF.pure (fun _ => none, fun _ => none)
theorem kap0_ok (m₁ m₂ : ℕ) : KernelOK (kap0 (w := w) (n := n) m₁ m₂) := by
  intro I Q tb h f hf
  simp only [kap0, PMF.support_pure, Set.mem_singleton_iff] at hf
  subst hf
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all
end OblivRAMLib2.Lift
end
section
set_option autoImplicit false
namespace OblivRAMLib2.ScanX
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.ScanHT2 OblivRAMLib2.Lift
variable {w n K : ℕ}
theorem htCostX_mono {m₁ m₂ : ℕ} {M : Machine w K} {fuel : ℕ} {Cb Cl Ce Cb' Cl' Ce' : ℝ}
    {Sp Sp' : ℕ} (h : HTCostX n m₁ m₂ M fuel Cb Cl Ce Sp) (h1 : Cb ≤ Cb') (h2 : Cl ≤ Cl')
    (h3 : Ce ≤ Ce') (h4 : Sp ≤ Sp') : HTCostX n m₁ m₂ M fuel Cb' Cl' Ce' Sp' := by
  intro O a T π x hx
  obtain ⟨c1, c2, c3, c4⟩ := h O a T π x hx
  exact ⟨c1.trans h1, fun p hp => (c2 p hp).trans h2, c3.trans h3, fun e he => by
    have := c4 e he; omega⟩
theorem elemTrace_lt (i : ℕ) (hi : i < n) : ∀ e ∈ elemTrace i, e.2 < 3 * n := by
  intro e he
  simp only [elemTrace, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp <;> omega
theorem scanTr_lt : ∀ e ∈ scanTr n, e.2 < 3 * n := by
  intro e he
  simp only [scanTr, List.mem_flatMap, List.mem_range] at he
  obtain ⟨i, hi, he⟩ := he
  exact elemTrace_lt i hi e he
end OblivRAMLib2.ScanX
end
section
set_option autoImplicit false
namespace CombX.Regimes
open OblivRAM OblivHT OblivHT2 CombX.Wrap
def haltM (w K : ℕ) : Machine w K := ⟨fun _ => .halt⟩
theorem run_haltM {w K : ℕ} (O : Oracle w) (r : Regs w K) (m : Mem w) :
    (haltM w K).run O 1 r m = PMF.pure (some (r, m, [])) := rfl
theorem lookups_haltM {w n K m₁ m₂ : ℕ} (O : Oracle w) (a : OblivHT.Adversary w n)
    (S₁ : Fin m₁ → Elem w) (S₂ : Fin m₂ → Elem w) :
    ∀ T (r : Regs w K) (m : Mem w) (h : LHist w) x,
      x ∈ (realLookupsX (haltM w K) 1 O a S₁ S₂ T r m h).support →
      ∃ r' h', x = some (r', m, h ++ h') ∧ ∀ p ∈ h', p.2 = [] := by
  intro T
  induction T with
  | zero =>
    intro r m h x hx
    simp only [realLookupsX, PMF.support_pure, Set.mem_singleton_iff] at hx
    exact ⟨r, [], by simp [hx], by simp⟩
  | succ T ih =>
    intro r m h x hx
    simp only [realLookupsX, run_haltM, PMF.pure_bind] at hx
    obtain ⟨r', h', hx', hh'⟩ := ih _ _ _ x hx
    refine ⟨r', (combAnswer S₁ S₂ (a.next h) (answer (setIn r (lookupCmdX S₁ S₂ (a.next h)))),
      []) :: h', by rw [hx']; simp, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · exact hh' p hp
theorem outer_le_one' {β : Type*} (p : PMF β) (s : Set β) : p.toOuterMeasure s ≤ 1 := by
  calc p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := (p.toOuterMeasure).mono (Set.subset_univ _)
    _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]
theorem close_of_one_le {α : Type*} (p q : PMF α) (ε : ℝ) (hε : 1 ≤ ε) : Close p q ε := by
  intro E
  have h1 : (p.toOuterMeasure E).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using outer_le_one' p E)
  have h2 : (q.toOuterMeasure E).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using outer_le_one' q E)
  have h3 := ENNReal.toReal_nonneg (a := p.toOuterMeasure E)
  have h4 := ENNReal.toReal_nonneg (a := q.toOuterMeasure E)
  rw [abs_le]; constructor <;> linarith
theorem cost_le_gen (P G n c l : ℝ) (hP : 0 < P) (hG : 1 ≤ G) (hn : 0 ≤ n) (hc : 0 ≤ c)
    (hl2 : 0 < l ^ 2) (h : c + 1 ≤ G ∨ l ^ 2 ≤ G) :
    P * n * (c + 1) ≤ (P * G) * n * (1 + c / l ^ 2) := by
  have key : c + 1 ≤ G * (1 + c / l ^ 2) := by
    have hq : 0 ≤ c / l ^ 2 := by positivity
    rcases h with h | h
    · nlinarith
    · have hq' : c / G ≤ c / l ^ 2 := div_le_div_of_nonneg_left hc hl2 h
      have : G * (c / G) = c := by field_simp
      have : G * (c / G) ≤ G * (c / l ^ 2) := mul_le_mul_of_nonneg_left hq' (by linarith)
      nlinarith
  calc P * n * (c + 1) ≤ P * n * (G * (1 + c / l ^ 2)) := by
        apply mul_le_mul_of_nonneg_left key; positivity
    _ = (P * G) * n * (1 + c / l ^ 2) := by ring
theorem cost_le (n c l : ℕ) (hl : 1 ≤ l) (h : c + 1 ≤ 2 ^ 40 ∨ l ^ 2 ≤ 2 ^ 40) :
    (2 : ℝ) ^ 1100 * n * (c + 1) ≤ 2 ^ 1140 * n * (1 + (c : ℝ) / (l : ℝ) ^ 2) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have e : (2 : ℝ) ^ 1140 = 2 ^ 1100 * 2 ^ 40 := by rw [← pow_add]
  rw [e]
  apply cost_le_gen _ _ _ _ _ (by positivity) (by norm_num) (by positivity) (by positivity)
    (by positivity)
  rcases h with h | h
  · left; exact_mod_cast h
  · right; exact_mod_cast h
theorem twelve_le (l : ℕ) (h : 16 ≤ l) : 3 * (4 * (l + 1)) ≤ l ^ 2 := by nlinarith
theorem big_le (n : ℕ) : 2 ^ 1100 * n + n ≤ 2 ^ 1140 * n := by
  have e : (2 : ℕ) ^ 1140 = 2 ^ 1100 * 2 ^ 40 := by rw [← pow_add]
  rw [e]
  have hA : 1 ≤ (2 : ℕ) ^ 1100 := Nat.one_le_two_pow
  have hG : 2 ≤ (2 : ℕ) ^ 40 := by norm_num
  generalize (2 : ℕ) ^ 1100 = A at hA ⊢
  generalize (2 : ℕ) ^ 40 = G at hG ⊢
  clear e
  have h2 : n ≤ A * n := Nat.le_mul_of_pos_left n hA
  calc A * n + n ≤ A * n * 2 := by omega
    _ ≤ A * n * G := Nat.mul_le_mul_left _ hG
    _ = A * G * n := by ring
end CombX.Regimes
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def IsORP (w s n : ℕ) (c : Circuit (Word w)) (o : ℕ) : Prop :=
  ∀ x y : Fin n → Rec w s,
    uprob (fun t : c.Tape => readRecs w s n o (c.run t (loadRecs x)) = y) =
      uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y)
def IsInter (w s n₀ n₁ : ℕ) (c : Circuit (Word w)) : Prop :=
  ∀ x y : Fin (n₀ + n₁) → Rec w s,
    uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × c.Tape =>
        OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
      uprob (fun π : Equiv.Perm (Fin (n₀ + n₁)) => x ∘ π = y)
theorem loadRecs_of_lt {w s n : ℕ} (x : Fin n → Rec w s) (b : ℕ) (hb : b < s * n) :
    ∃ (h1 : b / s < n) (h2 : b % s < s), loadRecs x b = x ⟨b / s, h1⟩ ⟨b % s, h2⟩ := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hb
    · exact h
  refine ⟨(Nat.div_lt_iff_lt_mul hs).2 (by rw [Nat.mul_comm]; exact hb), Nat.mod_lt _ hs, ?_⟩
  unfold loadRecs
  rw [dif_pos hb]
theorem loadRecs_append_left {w s n₁ n₂ : ℕ} (z₁ : Fin n₁ → Rec w s) (z₂ : Fin n₂ → Rec w s)
    (b : ℕ) (hb : b < s * n₁) : loadRecs (Fin.append z₁ z₂) b = loadRecs z₁ b := by
  have hb' : b < s * (n₁ + n₂) := by rw [Nat.mul_add]; omega
  obtain ⟨h1, h2, e1⟩ := loadRecs_of_lt (Fin.append z₁ z₂) b hb'
  obtain ⟨h1', h2', e2⟩ := loadRecs_of_lt z₁ b hb
  rw [e1, e2]
  rw [show (⟨b / s, h1⟩ : Fin (n₁ + n₂)) = Fin.castAdd n₂ ⟨b / s, h1'⟩ from rfl, Fin.append_left]
theorem loadRecs_append_right {w s n₁ n₂ : ℕ} (z₁ : Fin n₁ → Rec w s) (z₂ : Fin n₂ → Rec w s)
    (b : ℕ) (hb : b < s * n₂) :
    loadRecs (Fin.append z₁ z₂) (s * n₁ + b) = loadRecs z₂ b := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hb
    · exact h
  have hb' : s * n₁ + b < s * (n₁ + n₂) := by rw [Nat.mul_add]; omega
  obtain ⟨h1, h2, e1⟩ := loadRecs_of_lt (Fin.append z₁ z₂) _ hb'
  obtain ⟨h1', h2', e2⟩ := loadRecs_of_lt z₂ b hb
  rw [e1, e2]
  have hd : (s * n₁ + b) / s = n₁ + b / s := Nat.mul_add_div hs _ _
  have hm : (s * n₁ + b) % s = b % s := Nat.mul_add_mod _ _ _
  have : (⟨(s * n₁ + b) / s, h1⟩ : Fin (n₁ + n₂)) = Fin.natAdd n₁ ⟨b / s, h1'⟩ :=
    Fin.ext (by simp [hd])
  rw [this, Fin.append_right]
  congr 1
  exact Fin.ext hm
theorem loadRecs_append_high {w s n₁ n₂ : ℕ} (z₁ : Fin n₁ → Rec w s) (z₂ : Fin n₂ → Rec w s)
    (b : ℕ) (hb : s * (n₁ + n₂) ≤ b) : loadRecs (Fin.append z₁ z₂) b = Word.zero w :=
  loadRecs_high _ _ hb
def lcomm (α β γ : Type*) : α × (β × γ) ≃ β × (α × γ) where
  toFun q := (q.2.1, (q.1, q.2.2))
  invFun q := (q.2.1, (q.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
section Step
variable {w s n₁ n₂ : ℕ} (c₁ c₂ ci : Circuit (Word w)) (o₁ o₂ : ℕ)
def D1 (s n₁ n₂ : ℕ) : ℕ := s * (n₁ + n₂) + 1
def D2 (s n₁ n₂ : ℕ) (c₁ : Circuit (Word w)) (o₁ : ℕ) : ℕ :=
  D1 s n₁ n₂ + (bnd c₁ + o₁ + s * n₁ + 1)
def D3 (s n₁ n₂ : ℕ) (c₁ c₂ : Circuit (Word w)) (o₁ o₂ : ℕ) : ℕ :=
  D2 s n₁ n₂ c₁ o₁ + (bnd c₂ + o₂ + s * n₂ + 1)
abbrev mv1 (s n₁ n₂ : ℕ) : Circuit (Word w) :=
  copyC (copyBlock 0 (D1 s n₁ n₂) (s * n₁) (by unfold D1; omega))
abbrev mv2 (s n₁ n₂ : ℕ) (c₁ : Circuit (Word w)) (o₁ : ℕ) : Circuit (Word w) :=
  copyC (copyBlock (s * n₁) (D2 s n₁ n₂ c₁ o₁) (s * n₂) (by unfold D2 D1; rw [Nat.mul_add]; omega))
abbrev mv3a (s n₁ n₂ : ℕ) (c₁ c₂ : Circuit (Word w)) (o₁ o₂ : ℕ) : Circuit (Word w) :=
  copyC (copyBlock (D1 s n₁ n₂ + o₁) (D3 s n₁ n₂ c₁ c₂ o₁ o₂) (s * n₁) (by unfold D3 D2; omega))
abbrev mv3b (s n₁ n₂ : ℕ) (c₁ c₂ : Circuit (Word w)) (o₁ o₂ : ℕ) : Circuit (Word w) :=
  copyC (copyBlock (D2 s n₁ n₂ c₁ o₁ + o₂) (D3 s n₁ n₂ c₁ c₂ o₁ o₂ + s * n₁) (s * n₂)
    (by unfold D3; omega))
abbrev stepC (s n₁ n₂ : ℕ) : Circuit (Word w) :=
  mv1 s n₁ n₂ ++ (shiftC c₁ (D1 s n₁ n₂) ++ (mv2 s n₁ n₂ c₁ o₁ ++
    (shiftC c₂ (D2 s n₁ n₂ c₁ o₁) ++ (mv3a s n₁ n₂ c₁ c₂ o₁ o₂ ++
      (mv3b s n₁ n₂ c₁ c₂ o₁ o₂ ++ shiftC ci (D3 s n₁ n₂ c₁ c₂ o₁ o₂))))))
def stepTape (s n₁ n₂ : ℕ) :
    (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂).Tape ≃ c₁.Tape × (c₂.Tape × ci.Tape) :=
  (tapeDropDet _ _ (copyC_det _)).trans ((tapeAppend _ _).trans (Equiv.prodCongr
    (tapeShift _ c₁) ((tapeDropDet _ _ (copyC_det _)).trans ((tapeAppend _ _).trans
      (Equiv.prodCongr (tapeShift _ c₂) ((tapeDropDet _ _ (copyC_det _)).trans
        ((tapeDropDet _ _ (copyC_det _)).trans (tapeShift _ ci))))))))
theorem stepC_cost (s n₁ n₂ : ℕ) :
    (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂).cost = c₁.cost + c₂.cost + ci.cost + 4 * (s * (n₁ + n₂)) := by
  simp only [stepC, cost_append, shiftC_cost, copyC_cost, copyBlock_length]
  ring
end Step
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem readRecs_apply (w s n o : ℕ) (M : ℕ → Word w) (i : Fin n) (j : Fin s) :
    readRecs w s n o M i j = M (o + s * i + j) := rfl
theorem loadRecs_readRecs_eq {w s n o : ℕ} (M : ℕ → Word w) (b : ℕ) (hb : b < s * n) :
    loadRecs (readRecs w s n o M) b = M (o + b) := by
  obtain ⟨h1, h2, e⟩ := loadRecs_of_lt (readRecs w s n o M) b hb
  rw [e, readRecs_apply]
  congr 1
  simp only
  have := Nat.div_add_mod b s
  omega
theorem stepMem {w s n₁ n₂ : ℕ} (c₁ c₂ ci : Circuit (Word w)) (o₁ o₂ : ℕ)
    (x : Fin (n₁ + n₂) → Rec w s)
    (t1 : (mv1 s n₁ n₂ : Circuit (Word w)).Tape)
    (t2 : (shiftC c₁ (D1 s n₁ n₂)).Tape)
    (t3 : (mv2 s n₁ n₂ c₁ o₁ : Circuit (Word w)).Tape)
    (t4 : (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)).Tape)
    (t5 : (mv3a s n₁ n₂ c₁ c₂ o₁ o₂ : Circuit (Word w)).Tape)
    (t6 : (mv3b s n₁ n₂ c₁ c₂ o₁ o₂ : Circuit (Word w)).Tape)
    (t7 : (shiftC ci (D3 s n₁ n₂ c₁ c₂ o₁ o₂)).Tape) :
    readRecs w s (n₁ + n₂) (D3 s n₁ n₂ c₁ c₂ o₁ o₂)
      (Circuit.run (shiftC ci (D3 s n₁ n₂ c₁ c₂ o₁ o₂)) t7
        (Circuit.run (mv3b s n₁ n₂ c₁ c₂ o₁ o₂) t6
          (Circuit.run (mv3a s n₁ n₂ c₁ c₂ o₁ o₂) t5
            (Circuit.run (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)) t4
              (Circuit.run (mv2 s n₁ n₂ c₁ o₁) t3
                (Circuit.run (shiftC c₁ (D1 s n₁ n₂)) t2
                  (Circuit.run (mv1 s n₁ n₂) t1 (loadRecs x)))))))) =
      OptShuffle.output ci (tapeShift _ ci t7)
        (Fin.append
          (readRecs w s n₁ o₁ (Circuit.run c₁ (tapeShift _ c₁ t2)
            (loadRecs fun i => x (Fin.castAdd n₂ i))))
          (readRecs w s n₂ o₂ (Circuit.run c₂ (tapeShift _ c₂ t4)
            (loadRecs fun i => x (Fin.natAdd n₁ i))))) := by
  set x₁ : Fin n₁ → Rec w s := fun i => x (Fin.castAdd n₂ i) with hx₁
  set x₂ : Fin n₂ → Rec w s := fun i => x (Fin.natAdd n₁ i) with hx₂
  have hx : x = Fin.append x₁ x₂ := (Fin.append_castAdd_natAdd).symm
  set S₁ := s * n₁ with hS₁
  set S₂ := s * n₂ with hS₂
  have hN : s * (n₁ + n₂) = S₁ + S₂ := by rw [Nat.mul_add]
  have e₁ : (D1 s n₁ n₂) = S₁ + S₂ + 1 := by rw [D1, hN]
  have e₂ : (D2 s n₁ n₂ c₁ o₁) = (D1 s n₁ n₂) + (bnd c₁ + o₁ + S₁ + 1) := rfl
  have e₃ : (D3 s n₁ n₂ c₁ c₂ o₁ o₂) = (D2 s n₁ n₂ c₁ o₁) + (bnd c₂ + o₂ + S₂ + 1) := rfl
  set M0 := loadRecs x with hM0
  set M1 := Circuit.run (mv1 s n₁ n₂ : Circuit (Word w)) t1 M0 with hM1
  have H1 : ∀ a, M1 a = if (D1 s n₁ n₂) ≤ a ∧ a < (D1 s n₁ n₂) + S₁ then M0 (a - (D1 s n₁ n₂) + 0) else M0 a :=
    fun a => run_copyBlock _ _ _ _ (by omega) t1 M0 a
  have H1a : ∀ a, a < (D1 s n₁ n₂) → M1 a = M0 a := fun a ha => by rw [H1, if_neg (by omega)]
  have H1b : (fun b => M1 (b + (D1 s n₁ n₂))) = loadRecs x₁ := by
    funext b
    rw [H1]
    by_cases hb : b < S₁
    · rw [if_pos (by omega), show b + (D1 s n₁ n₂) - (D1 s n₁ n₂) + 0 = b by omega, hM0, hx,
        loadRecs_append_left _ _ _ hb]
    · rw [if_neg (by omega), hM0, loadRecs_high _ _ (by omega), loadRecs_high _ _ (by omega)]
  set u₁ := tapeShift (D1 s n₁ n₂) c₁ t2
  set M2 := Circuit.run (shiftC c₁ (D1 s n₁ n₂)) t2 M1 with hM2
  have H2a : ∀ a, a < (D1 s n₁ n₂) → M2 a = M1 a := fun a ha => run_shiftC_low _ _ _ _ _ ha
  have H2b : ∀ b, M2 (b + (D1 s n₁ n₂)) = Circuit.run c₁ u₁ (loadRecs x₁) b := by
    intro b
    have := congrFun (run_shiftC_high (D1 s n₁ n₂) c₁ t2 M1) b
    rw [H1b] at this
    exact this
  have H2c : ∀ a, (D1 s n₁ n₂) + bnd c₁ + S₁ ≤ a → M2 a = Word.zero w := by
    intro a ha
    rw [show a = (a - (D1 s n₁ n₂)) + (D1 s n₁ n₂) by omega, H2b, run_frame _ _ _ _ (by omega),
      loadRecs_high _ _ (by omega)]
  set M3 := Circuit.run (mv2 s n₁ n₂ c₁ o₁ : Circuit (Word w)) t3 M2 with hM3
  have H3 : ∀ a, M3 a = if (D2 s n₁ n₂ c₁ o₁) ≤ a ∧ a < (D2 s n₁ n₂ c₁ o₁) + S₂ then M2 (a - (D2 s n₁ n₂ c₁ o₁) + S₁) else M2 a :=
    fun a => run_copyBlock _ _ _ _ (by omega) t3 M2 a
  have H3a : ∀ a, a < (D2 s n₁ n₂ c₁ o₁) → M3 a = M2 a := fun a ha => by rw [H3, if_neg (by omega)]
  have H3b : (fun b => M3 (b + (D2 s n₁ n₂ c₁ o₁))) = loadRecs x₂ := by
    funext b
    rw [H3]
    by_cases hb : b < S₂
    · rw [if_pos (by omega), show b + (D2 s n₁ n₂ c₁ o₁) - (D2 s n₁ n₂ c₁ o₁) + S₁ = S₁ + b by omega, H2a _ (by omega),
        H1a _ (by omega), hM0, hx, loadRecs_append_right _ _ _ hb]
    · rw [if_neg (by omega), H2c _ (by omega), loadRecs_high _ _ (by omega)]
  set u₂ := tapeShift (D2 s n₁ n₂ c₁ o₁) c₂ t4
  set M4 := Circuit.run (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)) t4 M3 with hM4
  have H4a : ∀ a, a < (D2 s n₁ n₂ c₁ o₁) → M4 a = M2 a := fun a ha =>
    (run_shiftC_low _ _ _ _ _ ha).trans (H3a _ ha)
  have H4b : ∀ b, M4 (b + (D2 s n₁ n₂ c₁ o₁)) = Circuit.run c₂ u₂ (loadRecs x₂) b := by
    intro b
    have := congrFun (run_shiftC_high (D2 s n₁ n₂ c₁ o₁) c₂ t4 M3) b
    rw [H3b] at this
    exact this
  have H4c : ∀ a, (D2 s n₁ n₂ c₁ o₁) + bnd c₂ + S₂ ≤ a → M4 a = Word.zero w := by
    intro a ha
    rw [show a = (a - (D2 s n₁ n₂ c₁ o₁)) + (D2 s n₁ n₂ c₁ o₁) by omega, H4b, run_frame _ _ _ _ (by omega),
      loadRecs_high _ _ (by omega)]
  set M5 := Circuit.run (mv3a s n₁ n₂ c₁ c₂ o₁ o₂ : Circuit (Word w)) t5 M4 with hM5
  have H5 : ∀ a, M5 a = if (D3 s n₁ n₂ c₁ c₂ o₁ o₂) ≤ a ∧ a < (D3 s n₁ n₂ c₁ c₂ o₁ o₂) + S₁ then M4 (a - (D3 s n₁ n₂ c₁ c₂ o₁ o₂) + ((D1 s n₁ n₂) + o₁)) else M4 a :=
    fun a => run_copyBlock _ _ _ _ (by omega) t5 M4 a
  set M6 := Circuit.run (mv3b s n₁ n₂ c₁ c₂ o₁ o₂ : Circuit (Word w)) t6 M5 with hM6
  have H6 : ∀ a, M6 a = if (D3 s n₁ n₂ c₁ c₂ o₁ o₂) + S₁ ≤ a ∧ a < (D3 s n₁ n₂ c₁ c₂ o₁ o₂) + S₁ + S₂ then M5 (a - ((D3 s n₁ n₂ c₁ c₂ o₁ o₂) + S₁) + ((D2 s n₁ n₂ c₁ o₁) + o₂))
      else M5 a :=
    fun a => run_copyBlock _ _ _ _ (by omega) t6 M5 a
  set Z₁ := readRecs w s n₁ o₁ (Circuit.run c₁ u₁ (loadRecs x₁))
  set Z₂ := readRecs w s n₂ o₂ (Circuit.run c₂ u₂ (loadRecs x₂))
  have H6b : (fun b => M6 (b + (D3 s n₁ n₂ c₁ c₂ o₁ o₂))) = loadRecs (Fin.append Z₁ Z₂) := by
    funext b
    rw [H6]
    by_cases hb1 : b < S₁
    · rw [if_neg (by omega), H5, if_pos (by omega), show b + (D3 s n₁ n₂ c₁ c₂ o₁ o₂) - (D3 s n₁ n₂ c₁ c₂ o₁ o₂) + ((D1 s n₁ n₂) + o₁) = (o₁ + b) + (D1 s n₁ n₂)
        by omega, H4a _ (by omega), H2b, loadRecs_append_left _ _ _ hb1,
        loadRecs_readRecs_eq _ _ hb1]
    by_cases hb2 : b < S₁ + S₂
    · rw [if_pos (by omega), H5, if_neg (by omega),
        show b + (D3 s n₁ n₂ c₁ c₂ o₁ o₂) - ((D3 s n₁ n₂ c₁ c₂ o₁ o₂) + S₁) + ((D2 s n₁ n₂ c₁ o₁) + o₂) = (o₂ + (b - S₁)) + (D2 s n₁ n₂ c₁ o₁) by omega, H4b,
        show b = S₁ + (b - S₁) by omega, loadRecs_append_right _ _ _ (by omega),
        loadRecs_readRecs_eq _ _ (by omega)]
      congr 1; omega
    · rw [if_neg (by omega), H5, if_neg (by omega), H4c _ (by omega),
        loadRecs_append_high _ _ _ (by omega)]
  unfold OptShuffle.output
  funext i j
  rw [readRecs_apply, readRecs_apply]
  have := congrFun (run_shiftC_high (D3 s n₁ n₂ c₁ c₂ o₁ o₂) ci t7 M6) (0 + s * i + j)
  rw [H6b] at this
  rw [← this]
  congr 1
  omega
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
theorem stepTape_eq {w s n₁ n₂ : ℕ} (c₁ c₂ ci : Circuit (Word w)) (o₁ o₂ : ℕ)
    (t : (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂).Tape) :
    stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂ t =
      (tapeShift _ c₁ (tapeAppend (shiftC c₁ (D1 s n₁ n₂)) _ (tapeAppend (mv1 s n₁ n₂) _ t).2).1,
       (tapeShift _ c₂ (tapeAppend (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)) _
          (tapeAppend (mv2 s n₁ n₂ c₁ o₁) _
            (tapeAppend (shiftC c₁ (D1 s n₁ n₂)) _ (tapeAppend (mv1 s n₁ n₂) _ t).2).2).2).1,
        tapeShift _ ci (tapeAppend (mv3b s n₁ n₂ c₁ c₂ o₁ o₂) _
          (tapeAppend (mv3a s n₁ n₂ c₁ c₂ o₁ o₂) _
            (tapeAppend (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)) _
              (tapeAppend (mv2 s n₁ n₂ c₁ o₁) _
                (tapeAppend (shiftC c₁ (D1 s n₁ n₂)) _
                  (tapeAppend (mv1 s n₁ n₂) _ t).2).2).2).2).2).2)) := rfl
theorem stepC_output {w s n₁ n₂ : ℕ} (c₁ c₂ ci : Circuit (Word w)) (o₁ o₂ : ℕ)
    (x : Fin (n₁ + n₂) → Rec w s) (t : (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂).Tape) :
    readRecs w s (n₁ + n₂) (D3 s n₁ n₂ c₁ c₂ o₁ o₂)
        (Circuit.run (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂) t (loadRecs x)) =
      OptShuffle.output ci (stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂ t).2.2
        (Fin.append
          (readRecs w s n₁ o₁ (Circuit.run c₁ (stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂ t).1
            (loadRecs fun i => x (Fin.castAdd n₂ i))))
          (readRecs w s n₂ o₂ (Circuit.run c₂ (stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂ t).2.1
            (loadRecs fun i => x (Fin.natAdd n₁ i))))) := by
  rw [stepTape_eq]
  rw [run_append (mv1 s n₁ n₂) _ t]
  rw [run_append (shiftC c₁ (D1 s n₁ n₂)) _ (tapeAppend (mv1 s n₁ n₂) _ t).2]
  rw [run_append (mv2 s n₁ n₂ c₁ o₁) _]
  rw [run_append (shiftC c₂ (D2 s n₁ n₂ c₁ o₁)) _]
  rw [run_append (mv3a s n₁ n₂ c₁ c₂ o₁ o₂) _]
  rw [run_append (mv3b s n₁ n₂ c₁ c₂ o₁ o₂) _]
  exact stepMem c₁ c₂ ci o₁ o₂ x _ _ _ _ _ _ _
theorem stepC_isORP {w s n₁ n₂ : ℕ} (c₁ c₂ ci : Circuit (Word w)) (o₁ o₂ : ℕ)
    (h₁ : IsORP w s n₁ c₁ o₁) (h₂ : IsORP w s n₂ c₂ o₂) (hi : IsInter w s n₁ n₂ ci) :
    IsORP w s (n₁ + n₂) (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂) (D3 s n₁ n₂ c₁ c₂ o₁ o₂) := by
  intro x y
  classical
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : Fin n₁ → Rec w s, x₁ = fun i => x (Fin.castAdd n₂ i) := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : Fin n₂ → Rec w s, x₂ = fun i => x (Fin.natAdd n₁ i) := ⟨_, rfl⟩
  have hx : Fin.append x₁ x₂ = x := by rw [hx₁, hx₂]; exact Fin.append_castAdd_natAdd
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁ : c₁.Tape → Fin n₁ → Rec w s,
    Z₁ = fun u => readRecs w s n₁ o₁ (Circuit.run c₁ u (loadRecs x₁)) := ⟨_, rfl⟩
  obtain ⟨Z₂, hZ₂⟩ : ∃ Z₂ : c₂.Tape → Fin n₂ → Rec w s,
    Z₂ = fun u => readRecs w s n₂ o₂ (Circuit.run c₂ u (loadRecs x₂)) := ⟨_, rfl⟩
  have e1 : uprob (fun t => readRecs w s (n₁ + n₂) (D3 s n₁ n₂ c₁ c₂ o₁ o₂)
          (Circuit.run (stepC c₁ c₂ ci o₁ o₂ s n₁ n₂) t (loadRecs x)) = y)
      = uprob (fun t => (fun q : c₁.Tape × (c₂.Tape × ci.Tape) =>
          OptShuffle.output ci q.2.2 (Fin.append (Z₁ q.1) (Z₂ q.2.1)) = y)
            (stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂ t)) := by
    congr 1; funext t; rw [stepC_output, hZ₁, hZ₂, hx₁, hx₂]
  have e2 := uprob_equiv (stepTape c₁ c₂ ci o₁ o₂ s n₁ n₂) (fun q : c₁.Tape × (c₂.Tape × ci.Tape) =>
          OptShuffle.output ci q.2.2 (Fin.append (Z₁ q.1) (Z₂ q.2.1)) = y)
  have e3 := uprob_subst (R := c₂.Tape × ci.Tape) Z₁ (fun π : Equiv.Perm (Fin n₁) => x₁ ∘ π)
    (fun z => by rw [hZ₁]; exact h₁ x₁ z)
    (fun z r => OptShuffle.output ci r.2 (Fin.append z (Z₂ r.1)) = y)
  have e4 : uprob (fun q : c₂.Tape × (Equiv.Perm (Fin n₁) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.2.1) (Z₂ q.1)) = y) =
      uprob (fun q : Equiv.Perm (Fin n₁) × (c₂.Tape × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.1) (Z₂ q.2.1)) = y) :=
    uprob_equiv (lcomm (c₂.Tape) (Equiv.Perm (Fin n₁)) ci.Tape)
      (fun q : Equiv.Perm (Fin n₁) × (c₂.Tape × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.1) (Z₂ q.2.1)) = y)
  have e5 := uprob_subst (R := Equiv.Perm (Fin n₁) × ci.Tape) Z₂
    (fun π : Equiv.Perm (Fin n₂) => x₂ ∘ π) (fun z => by rw [hZ₂]; exact h₂ x₂ z)
    (fun z r => OptShuffle.output ci r.2 (Fin.append (x₁ ∘ r.1) z) = y)
  have e6 : uprob (fun q : Equiv.Perm (Fin n₁) × (Equiv.Perm (Fin n₂) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.1) (x₂ ∘ q.2.1)) = y) =
      uprob (fun q : Equiv.Perm (Fin n₂) × (Equiv.Perm (Fin n₁) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.2.1) (x₂ ∘ q.1)) = y) :=
    uprob_equiv (lcomm (Equiv.Perm (Fin n₁)) (Equiv.Perm (Fin n₂)) ci.Tape)
      (fun q : Equiv.Perm (Fin n₂) × (Equiv.Perm (Fin n₁) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.2.1) (x₂ ∘ q.1)) = y)
  have e7 : uprob (fun q : Equiv.Perm (Fin n₁) × (Equiv.Perm (Fin n₂) × ci.Tape) =>
        OptShuffle.output ci q.2.2 (Fin.append (x₁ ∘ q.1) (x₂ ∘ q.2.1)) = y) =
      uprob (fun q : Equiv.Perm (Fin n₁) × Equiv.Perm (Fin n₂) × ci.Tape =>
        OptShuffle.output ci q.2.2 (x ∘ OptShuffle.blockPerm q.1 q.2.1) = y) := by
    congr 1; funext q; rw [append_comp_blockPerm, hx]
  rw [e1, e2, e3, ← e4, e5, ← e6, e7]
  exact hi x y
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit OptCompact Finset
theorem uprob_true {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (h : ∀ ω, E ω) :
    uprob E = 1 := by
  classical
  rw [uprob_eq, filter_true_of_mem (fun ω _ => h ω), card_univ]
  have : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  field_simp
theorem rdPre_cost (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (rdPre w s n mark hs).cost = 4 * n + 1 := by
  rw [rdPre, cost_append, cost_append, rdC1, rdC2, cntC_cost, sampC_cost]
  simp [rdC3, cost_cons, cost_nil, zeroGate]
  ring
theorem rdPre_arity (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) :
    (rdPre w s n mark hs).MaxArity 8 :=
  maxArity_append (maxArity_mono (cntC_arity _ _ _ _ _ _ _ _) (by norm_num))
    (maxArity_append (maxArity_mono (sampC_arity _ _ _ _ _ _) (by norm_num))
      (maxArity_cons (by simp [zeroGate]) (fun g hg => by simp at hg)))
theorem rdPre_sample (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) (hn : n < 2 ^ w) :
    (rdPre w s n mark hs).MaxSample (2 ^ w) :=
  maxSample_append (maxSample_of_det Nat.one_le_two_pow (cntC_det _ _ _ _ _ _ _ _))
    (maxSample_append (maxSample_mono (sampC_sample _ _ _ _ _ _) hn.le)
      (maxSample_cons (by simp [zeroGate]; exact Nat.one_le_two_pow) (fun g hg => by simp at hg)))
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit OptCompact Finset
theorem card_rdA (w s n : ℕ) (mark : Word w → Bool) (hs : 0 < s) (r : ℕ)
    (B : Fin n → Bool) (hB : cnt B = r) :
    (univ.filter fun u : (rdPre w s n mark hs).Tape => rdA w s n mark hs u r = B).card =
      Fintype.card (rdC1 w s n mark hs).Tape *
        (r.factorial * (n - r).factorial * Fintype.card (rdC3 w s n).Tape) := by
  classical
  unfold rdA rdProj
  rw [card_filter_equiv_snd (tapeAppend (rdC1 w s n mark hs) (rdC2 w s n ++ rdC3 w s n))
    (fun v => samp w (s * n + n) (s * n) n 0 _ (tapeAppend (rdC2 w s n) (rdC3 w s n) v).1 r = B)]
  rw [card_filter_equiv_fst (tapeAppend (rdC2 w s n) (rdC3 w s n))
    (fun z => samp w (s * n + n) (s * n) n 0 _ z r = B)]
  rw [card_samp _ _ _ _ _ _ r B hB]
def itag (w n₀ : ℕ) (i : ℕ) : Word w := if i < n₀ then wnat w 1 else Word.zero w
def imark (w : ℕ) (h : Word w) : Bool := decide (h.val ≠ 0)
theorem itag_mark {w n₀ : ℕ} (hw : 1 < 2 ^ w) (i : ℕ) :
    imark w (itag w n₀ i) = decide (i < n₀) := by
  unfold imark itag
  split_ifs with h
  · simp [h, wnat_val hw]
  · simp [h, Word.zero]
theorem intersperse_of_dist (hdist : DistStmt) (w s n₀ n₁ : ℕ) (hs : 0 < s)
    (hn : n₀ + n₁ < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * s * (n₀ + n₁) ∧
      ∀ (x y : Fin (n₀ + n₁) → Rec w s),
        uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × c.Tape =>
            OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (n₀ + n₁)) => x ∘ π = y) := by
  set n := n₀ + n₁ with hndef
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · refine ⟨[], fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [cost_nil], ?_⟩
    intro x y
    have hxy : ∀ f : Fin (n₀ + n₁) → Rec w s, f = y := fun f => funext fun i => by
      have := i.2; omega
    rw [uprob_true _ (fun _ => hxy _), uprob_true _ (fun _ => hxy _)]
  have hw : 1 < 2 ^ w := by omega
  have hs1 : 0 < s + 1 := by omega
  obtain ⟨cd, hdet, har, hcost, σ, hσ⟩ := hdist w (s + 1) n hs1 (imark w) hn
  let c : Circuit (Word w) := expandC w s n (itag w n₀) ++
    (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · exact maxArity_append (maxArity_mono (expandC_arity _ _ _ _) (by norm_num))
      (maxArity_append (rdPre_arity _ _ _ _ _)
        (maxArity_append har (maxArity_mono (copyC_arity _) (by norm_num))))
  · exact maxSample_append (maxSample_of_det Nat.one_le_two_pow (expandC_det _ _ _ _))
      (maxSample_append (rdPre_sample _ _ _ _ _ hn)
        (maxSample_append (maxSample_of_det Nat.one_le_two_pow hdet)
          (maxSample_of_det Nat.one_le_two_pow (copyC_det _))))
  · show Circuit.cost (expandC w s n (itag w n₀) ++
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))) ≤ _
    rw [cost_append (expandC w s n (itag w n₀)), expandC_cost,
      cost_append (rdPre w (s + 1) n (imark w) hs1), rdPre_cost, cost_append cd, compressC_cost]
    have h2 : (2 : ℕ) ^ 1002 = 4 * 2 ^ 1000 := by
      rw [show 1002 = 2 + 1000 from rfl, pow_add]; norm_num
    have hK : 8 ≤ (2 : ℕ) ^ 1000 :=
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ 1000 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    have hsn : n ≤ s * n := Nat.le_mul_of_pos_left n hs
    rw [← hndef, h2]
    generalize (2 : ℕ) ^ 1000 = K at *
    have h3 : 8 * (s * n) ≤ K * (s * n) := Nat.mul_le_mul_right _ hK
    have h4 : K * (s + 1) * n ≤ 2 * (K * (s * n)) := by
      have : K * n ≤ K * (s * n) := Nat.mul_le_mul_left _ hsn
      nlinarith
    nlinarith
  intro x y
  set m := firstBlock n₀ n₁ with hm
  let T := c.Tape
  have hmarks : ∀ x' : Fin n → Rec w s,
      (fun i => imark w (header hs1 (tagged x' (itag w n₀) i))) = m := by
    intro x'; funext i
    simp only [header, tagged, Fin.cons_zero]
    show imark w (itag w n₀ i) = _
    rw [itag_mark hw]; rfl
  have hcm : cnt m = n₀ := by
    unfold cnt
    simp only [m, firstBlock, decide_eq_true_eq]
    exact card_fin_lt _ _ (by omega)
  have hn₀ : n₀ ≤ n := by omega
  let A : T → Fin n → Bool := fun t =>
    rdA w (s + 1) n (imark w) hs1
      ((tapeAppend (rdPre w (s + 1) n (imark w) hs1) (cd ++ compressC w s n)
        ((tapeAppend (expandC w s n (itag w n₀))
          (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n)) t).2)).1) n₀
  have hcntA : ∀ t, cnt (A t) = n₀ := fun t => cnt_samp _ _ _ _ _ _ _ _ hn₀
  have hcount : ∀ (x' : Fin n → Rec w s) (t : T),
      countMarked (fun r => imark w (header hs1 r)) (tagged x' (itag w n₀)) =
        (univ.filter fun i => A t i = true).card := by
    intro x' t
    show cnt _ = cnt _
    rw [hmarks, hcm, hcntA]
  have hout : ∀ (x' : Fin n → Rec w s) (t : T),
      OptShuffle.output c t x' = x' ∘ σ m (A t) := by
    intro x' t
    unfold OptShuffle.output
    show readRecs w s n 0 (Circuit.run (expandC w s n (itag w n₀) ++
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n))) t (loadRecs x')) = _
    rw [run_append (expandC w s n (itag w n₀)), run_expandC hs,
      run_append (rdPre w (s + 1) n (imark w) hs1), run_rdPre w (s + 1) n (imark w) hs1 hn,
      run_append cd, readRecs_compressC hs]
    rw [hmarks, hcm]
    have key : ∀ t3, readRecs w (s + 1) n 0 (cd.run t3 (loadRecsBits (tagged x' (itag w n₀)) (A t)))
        = tagged x' (itag w n₀) ∘ σ m (A t) := fun t3 => by
      have := (hσ _ (A t) (hcount x' t) t3).1; rwa [hmarks] at this
    rw [key]
    funext i j
    simp only [Function.comp, tagged, Fin.cons_succ]
  have hσ' : ∀ t, m ∘ σ m (A t) = A t := by
    intro t
    obtain ⟨t0⟩ := (inferInstance : Nonempty cd.Tape)
    have h := hσ (tagged x (itag w n₀)) (A t) (hcount x t) t0
    have h2 := h.2.2
    rw [h.1, hmarks] at h2
    funext i
    have h3 := h2 i
    simp only [Function.comp] at h3 ⊢
    rw [← h3]
    exact (congrFun (hmarks x) _).symm
  classical
  set K := Fintype.card (expandC w s n (itag w n₀)).Tape *
      ((Fintype.card (rdC1 w (s + 1) n (imark w) hs1).Tape *
        (n₀.factorial * (n - n₀).factorial * Fintype.card (rdC3 w (s + 1) n).Tape)) *
          Fintype.card (cd ++ compressC w s n).Tape) with hK
  have hK0 : 0 < K := by
    rw [hK]
    have := Nat.factorial_pos n₀
    have := Nat.factorial_pos (n - n₀)
    have : 0 < Fintype.card (expandC w s n (itag w n₀)).Tape := Fintype.card_pos
    have : 0 < Fintype.card (rdC1 w (s + 1) n (imark w) hs1).Tape := Fintype.card_pos
    have : 0 < Fintype.card (rdC3 w (s + 1) n).Tape := Fintype.card_pos
    have : 0 < Fintype.card (cd ++ compressC w s n).Tape := Fintype.card_pos
    positivity
  have hA : ∀ B, cnt B = cnt m → (univ.filter fun t => A t = B).card = K := by
    intro B hB
    rw [hcm] at hB
    rw [card_filter_equiv_snd (tapeAppend (expandC w s n (itag w n₀))
      (rdPre w (s + 1) n (imark w) hs1 ++ (cd ++ compressC w s n)))
      (fun v => rdA w (s + 1) n (imark w) hs1
        ((tapeAppend (rdPre w (s + 1) n (imark w) hs1) (cd ++ compressC w s n) v).1) n₀ = B)]
    rw [card_filter_equiv_fst (tapeAppend (rdPre w (s + 1) n (imark w) hs1)
      (cd ++ compressC w s n)) (fun u => rdA w (s + 1) n (imark w) hs1 u n₀ = B)]
    rw [card_rdA _ _ _ _ _ _ B hB]
  have step : uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
      OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
      uprob (fun q : (Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁)) × T =>
        x ∘ ⇑(bP q.1 * σ m (A q.2)) = y) := by
    calc _ = uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
          x ∘ ⇑(bP (ω.1, ω.2.1) * σ m (A ω.2.2)) = y) := by
          congr 1; funext ω
          rw [hout, Equiv.Perm.coe_mul]
          rfl
      _ = _ := (uprob_equiv (Equiv.prodAssoc _ _ _) _).symm
  change uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × T =>
      OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) = _
  rw [step]
  exact uprob_comp_of_fiber _ K hK0
    (fiber_card m bP bP_inj bP_pres bP_surj A (fun B => σ m B) hσ' K hA) x y
end OptShuffleAux
end
section
namespace OptShuffleAux
open OblivCircuit Finset
def InterStmt : Prop :=
  ∀ (w s n₀ n₁ : ℕ) (hs : 0 < s) (hn : n₀ + n₁ < 2 ^ w),
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1002 * s * (n₀ + n₁) ∧
      ∀ (x y : Fin (n₀ + n₁) → Rec w s),
        uprob (fun ω : Equiv.Perm (Fin n₀) × Equiv.Perm (Fin n₁) × c.Tape =>
            OptShuffle.output c ω.2.2 (x ∘ OptShuffle.blockPerm ω.1 ω.2.1) = y) =
          uprob (fun π : Equiv.Perm (Fin (n₀ + n₁)) => x ∘ π = y)
theorem uprob_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (P : Prop) [Decidable P] :
    uprob (fun _ : Ω => P) = if P then 1 else 0 := by
  classical
  split_ifs with h
  · exact uprob_true _ (fun _ => h)
  · rw [uprob_eq]; simp [h]
def copyDown (S T L : ℕ) (h : T < S) : List CP :=
  (List.range L).map fun a => ⟨(S + a, T + a), by show S + a ≠ T + a; omega⟩
theorem copyDown_length (S T L : ℕ) (h : T < S) : (copyDown S T L h).length = L := by
  simp [copyDown]
theorem copyDown_safe (S T L : ℕ) (h : T < S) (hL : T + L ≤ S) : Safe (copyDown S T L h) := by
  unfold Safe copyDown
  rw [List.pairwise_map]
  have : (List.range L).Pairwise fun a b => a < b ∧ b < L := by
    have h1 := List.pairwise_lt_range (n := L)
    have h2 : ∀ b ∈ List.range L, b < L := fun b hb => List.mem_range.1 hb
    rw [List.pairwise_iff_get] at h1 ⊢
    intro i j hij
    exact ⟨h1 i j hij, h2 _ (List.get_mem _ _)⟩
  refine this.imp ?_
  rintro a b ⟨hab, hb⟩
  show T + a ≠ T + b ∧ T + a ≠ S + b
  omega
theorem run_copyDown {W : Type} (S T L : ℕ) (h : T < S) (hL : T + L ≤ S)
    (t : (copyC (copyDown S T L h) : Circuit W).Tape) (mem : ℕ → W) (a : ℕ) :
    Circuit.run (copyC (copyDown S T L h)) t mem a =
      if T ≤ a ∧ a < T + L then mem (a - T + S) else mem a := by
  split_ifs with ha
  · have hmem : (⟨(S + (a - T), T + (a - T)), by show S + (a - T) ≠ T + (a - T); omega⟩ : CP) ∈
        copyDown S T L h := by
      simp only [copyDown, List.mem_map, List.mem_range]
      exact ⟨a - T, by omega, rfl⟩
    have := run_copyC_dst _ (copyDown_safe S T L h hL) t mem _ hmem
    simp only at this
    rw [show T + (a - T) = a by omega] at this
    rw [this, Nat.add_comm]
  · apply run_copyC_other
    intro p hp
    simp only [copyDown, List.mem_map, List.mem_range] at hp
    obtain ⟨b, hb, rfl⟩ := hp
    show T + b ≠ a
    omega
theorem perm_trivial {n : ℕ} (hn : n ≤ 1) (π : Equiv.Perm (Fin n)) : π = 1 := by
  ext i
  have := (π i).2
  have := i.2
  simp only [Equiv.Perm.coe_one, id_eq]
  omega
theorem orp_rec (hI : InterStmt) (w s : ℕ) (hs : 0 < s) : ∀ n, n < 2 ^ w →
    ∃ (c : Circuit (Word w)) (o : ℕ), IsORP w s n c o ∧ c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ (2 ^ 1002 + 4) * s * n * Nat.clog 2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_cases hn1 : n ≤ 1
  · refine ⟨[], 0, ?_, fun g hg => by simp at hg, fun g hg => by simp at hg, by simp [cost_nil]⟩
    intro x y
    have e1 : (fun t : Circuit.Tape ([] : Circuit (Word w)) =>
        readRecs w s n 0 (Circuit.run [] t (loadRecs x)) = y) = fun _ => x = y := by
      funext t; rw [show Circuit.run [] t (loadRecs x) = loadRecs x from rfl, readRecs_loadRecs]
    have e2 : (fun π : Equiv.Perm (Fin n) => x ∘ π = y) = fun _ => x = y := by
      funext π; rw [perm_trivial hn1 π]; rfl
    rw [e1, e2, uprob_const, uprob_const]
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = (n + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ = n / 2 := ⟨_, rfl⟩
  have hL : Nat.clog 2 n = Nat.clog 2 n₁ + 1 := by
    rw [Nat.clog_of_two_le (by norm_num) (by omega), hn₁, show n + 2 - 1 = n + 1 by omega]
  have hL2 : Nat.clog 2 n₂ ≤ Nat.clog 2 n₁ := Nat.clog_mono_right 2 (by omega)
  obtain ⟨c₁, o₁, h₁, a₁, m₁, k₁⟩ := ih n₁ (by omega) (by omega)
  obtain ⟨c₂, o₂, h₂, a₂, m₂, k₂⟩ := ih n₂ (by omega) (by omega)
  obtain ⟨ci, ai, mi, ki, hi⟩ := hI w s n₁ n₂ hs (by omega)
  have hn12 : n = n₁ + n₂ := by omega
  subst hn12
  refine ⟨stepC c₁ c₂ ci o₁ o₂ s n₁ n₂, D3 s n₁ n₂ c₁ c₂ o₁ o₂,
    stepC_isORP c₁ c₂ ci o₁ o₂ h₁ h₂ hi, ?_, ?_, ?_⟩
  · refine maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) ?_
    refine maxArity_append (shiftC_arity a₁ _) ?_
    refine maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) ?_
    refine maxArity_append (shiftC_arity a₂ _) ?_
    refine maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) ?_
    exact maxArity_append (maxArity_mono (copyC_arity _) (by norm_num)) (shiftC_arity ai _)
  · have hd := fun l => maxSample_of_det (c := (copyC l : Circuit (Word w))) (Nat.one_le_two_pow (n := w))
      (copyC_det l)
    refine maxSample_append (hd _) ?_
    refine maxSample_append (shiftC_sample m₁ _) ?_
    refine maxSample_append (hd _) ?_
    refine maxSample_append (shiftC_sample m₂ _) ?_
    refine maxSample_append (hd _) ?_
    exact maxSample_append (hd _) (shiftC_sample mi _)
  · rw [stepC_cost, hL]
    have k₂' : c₂.cost ≤ (2 ^ 1002 + 4) * s * n₂ * Nat.clog 2 n₁ :=
      k₂.trans (Nat.mul_le_mul_left _ hL2)
    generalize Nat.clog 2 n₁ = L at *
    generalize (2 : ℕ) ^ 1002 = K at *
    nlinarith
theorem perfect_orp_of_inter (hI : InterStmt) (w s n : ℕ) (hs : 0 < s) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) ∧
      ∀ (x y : Fin n → Rec w s),
        c.prob (fun t => OptShuffle.output c t x = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y) := by
  obtain ⟨c, o, ho, ha, hm, hk⟩ := orp_rec hI w s hs n hn
  set F := o + bnd c + s * n + 1 with hF
  let up : Circuit (Word w) := copyC (copyBlock o F (s * n) (by omega))
  let dn : Circuit (Word w) := copyC (copyDown F 0 (s * n) (by omega))
  have hdet : (up ++ dn).Deterministic := by
    intro g hg
    rcases List.mem_append.1 hg with h | h
    exacts [copyC_det _ g h, copyC_det _ g h]
  refine ⟨c ++ (up ++ dn), ?_, ?_, ?_, ?_⟩
  · exact maxArity_append ha (maxArity_append (maxArity_mono (copyC_arity _) (by norm_num))
      (maxArity_mono (copyC_arity _) (by norm_num)))
  · exact maxSample_append hm (maxSample_of_det Nat.one_le_two_pow hdet)
  · rw [cost_append, cost_append]
    simp only [up, dn, copyC_cost, copyBlock_length, copyDown_length]
    have h4 : 4 ≤ (2 : ℕ) ^ 1002 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ 1002 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    rw [pow_succ]
    have e : 2 ^ 1002 * 2 * s * n * (Nat.clog 2 n + 1) =
        2 ^ 1002 * 2 * s * n * Nat.clog 2 n + 2 ^ 1002 * 2 * (s * n) := by ring
    rw [e]
    have hc : (2 ^ 1002 + 4) * s * n * Nat.clog 2 n ≤ 2 ^ 1002 * 2 * s * n * Nat.clog 2 n := by
      gcongr; omega
    have h5 : 2 * (s * n) + 2 * (s * n) ≤ 2 ^ 1002 * 2 * (s * n) := by
      have : 4 * (s * n) ≤ 2 ^ 1002 * 2 * (s * n) := Nat.mul_le_mul_right _ (by omega)
      omega
    omega
  intro x y
  have := uniqueTape (up ++ dn) hdet
  have hout : ∀ t : (c ++ (up ++ dn)).Tape, OptShuffle.output (c ++ (up ++ dn)) t x =
      readRecs w s n o (Circuit.run c (tapeAppend c (up ++ dn) t).1 (loadRecs x)) := by
    intro t
    unfold OptShuffle.output
    rw [run_append, run_append]
    funext i j
    rw [readRecs_apply, readRecs_apply]
    simp only [dn, up]
    rw [run_copyDown _ _ _ _ (by omega), if_pos (by
      constructor
      · omega
      · have h1 : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s i.2
        have := j.2; rw [Nat.mul_add] at h1; omega)]
    rw [run_copyBlock _ _ _ _ (by omega), if_pos (by
      constructor
      · omega
      · have h1 : s * (i + 1) ≤ s * n := Nat.mul_le_mul_left s i.2
        have := j.2; rw [Nat.mul_add] at h1; omega)]
    congr 1
    omega
  rw [prob_eq_uprob]
  calc uprob (fun t => OptShuffle.output (c ++ (up ++ dn)) t x = y)
      = uprob (fun t : (c ++ (up ++ dn)).Tape =>
          (fun u : c.Tape => readRecs w s n o (Circuit.run c u (loadRecs x)) = y)
            (((tapeAppend c (up ++ dn)).trans (Equiv.prodUnique _ _)) t)) := by
        congr 1; funext t; rw [hout]; rfl
    _ = _ := uprob_equiv _ (fun u : c.Tape => readRecs w s n o (Circuit.run c u (loadRecs x)) = y)
    _ = _ := ho x y
theorem perfect_orp_of_dist (hdist : DistStmt) (w s n : ℕ) (hs : 0 < s) (hn : n < 2 ^ w) :
    ∃ c : Circuit (Word w), c.MaxArity 8 ∧ c.MaxSample (2 ^ w) ∧
      c.cost ≤ 2 ^ 1003 * s * n * (Nat.clog 2 n + 1) ∧
      ∀ (x y : Fin n → Rec w s),
        c.prob (fun t => OptShuffle.output c t x = y) =
          uprob (fun π : Equiv.Perm (Fin n) => x ∘ π = y) :=
  perfect_orp_of_inter (fun w s n₀ n₁ hs hn => intersperse_of_dist hdist w s n₀ n₁ hs hn) w s n hs hn
end OptShuffleAux
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombX.R2Inst
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.Ctl OblivRAMLib2.Retag CombX.R2Q CombX.R2QW
variable {w : ℕ}
noncomputable def mkInp (n l τ mb : ℕ) (MP0 MB0 MC0 : Machine w 960) (fuP fuB fuC0 : ℕ) :
    Inp w :=
  ⟨n, l, τ, mb, OptShuffleAux.perfect_orp_of_dist
    (fun w s n hs mark hn => OptCompact.distribution w s n hs mark hn), retag (tagF τ 2) MP0, retag (tagF τ 4) MB0,
    retag (tagF τ 6) MC0, fuP, fuB, fuC0, Cb n l, 2 ^ 1139⟩
section gen
variable (n l mb : ℕ) {MP0 MB0 MC0 : Machine w 960} {fuP fuB fuC0 : ℕ}
  {jP : ℕ}
  {RepP : Oracle w → (Fin (n - Params.nK n l) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (n - Params.nK n l) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (n - Params.nK n l))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  {jB L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin (Params.muP l)) → Equiv.Perm Λ}
  {lay : (Fin (Params.muP l) → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin (Params.muP l))}
  {stp : (Fin (Params.muP l) → Option (OblivHTSpec.Bins jB)) → Λ → Fin mb → Option (Fin (Params.muP l))}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin (Params.muP l) → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin (Params.muP l))) → (Fin (Params.muP l) → Elem w) →
    Regs w 960 → Mem w → Prop}
  {teB : Trace} {LTB : OblivHTSpec.Bins jB → Trace}
  {jC : ℕ} {RepC : Oracle w → (Fin (Params.BB n l * mb) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (Params.BB n l * mb) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (Params.BB n l * mb))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
theorem fuel_tau (τ : ℕ) :
    F100 (mkInp n l τ mb MP0 MB0 MC0 fuP fuB fuC0).g =
      F100 (mkInp n l 0 mb MP0 MB0 MC0 fuP fuB fuC0).g := rfl
end gen
end CombX.R2Inst
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombX.R2Pile
open OblivRAM OblivHT OblivHT2 OblivHTSpec
section num
variable {w n l : ℕ}
theorem l_big (hl2 : 2 ^ 40 < l ^ 2) : 2 ^ 20 ≤ l := by
  by_contra h
  push Not at h
  have : l ^ 2 ≤ (2 ^ 20) ^ 2 := Nat.pow_le_pow_left h.le 2
  norm_num at this
  omega
theorem l64 (hl2 : 2 ^ 40 < l ^ 2) : 64 ≤ l := by
  have := l_big hl2; omega
theorem xx20 (hl2 : 2 ^ 40 < l ^ 2) : 20 ≤ Params.xx l :=
  Nat.le_log_of_pow_le (by norm_num) (l_big hl2)
theorem log_big (hc : 2 ^ 40 < Nat.clog 2 n + 1) : 10000 ≤ Nat.log 2 n := by
  by_contra h
  push Not at h
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : n ≤ 2 ^ 10000 :=
    h1.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3 : Nat.clog 2 n ≤ 10000 := Nat.clog_le_of_le_pow h2
  have : (2 : ℕ) ^ 40 = 1099511627776 := by norm_num
  omega
theorem log11 (hl : 1 ≤ l) (hln : l ^ 11 ≤ n) : 11 * Params.xx l ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ (11 * Params.xx l) = (2 ^ Params.xx l) ^ 11 := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ l ^ 11 := Nat.pow_le_pow_left (Params.two_pow_xx_le hl) 11
    _ ≤ n := hln
theorem nK_eq' : n - Params.nK n l = Params.nP n l := by
  unfold Params.nK; have : Params.nP n l ≤ n := Params.nP_le; omega
theorem nP_big (hl : 1 ≤ l) (hln : l ^ 11 ≤ n) (hc : 2 ^ 40 < Nat.clog 2 n + 1) :
    2 ^ 1099 ≤ Params.nP n l := by
  have hL := log_big hc
  have h11 := log11 hl hln
  set x := Params.xx l
  set L := Nat.log 2 n
  have hl2 : l ^ 2 ≤ 2 ^ (2 * x + 2) := by
    have : l ≤ 2 ^ (x + 1) := (Params.lt_two_pow_xx (l := l)).le
    calc l ^ 2 ≤ (2 ^ (x + 1)) ^ 2 := Nat.pow_le_pow_left this 2
      _ = 2 ^ (2 * x + 2) := by rw [← pow_mul]; ring_nf
  have hk : 1099 ≤ L - (2 * x + 2) := by omega
  have hpos : 0 < l ^ 2 := by positivity
  unfold Params.nP
  rw [Nat.le_div_iff_mul_le hpos]
  calc 2 ^ 1099 * l ^ 2 ≤ 2 ^ (L - (2 * x + 2)) * 2 ^ (2 * x + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hk) hl2
    _ = 2 ^ L := by rw [← pow_add]; congr 1; omega
    _ ≤ n := Nat.pow_log_le_self 2 (by have := Params.n_pos hl hln; omega)
theorem l9_le_nP (hln : l ^ 11 ≤ n) : l ^ 9 ≤ Params.nP n l := by
  rcases Nat.eq_zero_or_pos l with h0 | hpos
  · subst h0; simp
  unfold Params.nP
  rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
  exact hln
theorem m_le_nP (hl : 64 ≤ l) (hln : l ^ 11 ≤ n) : 4 * (l + 1) ≤ Params.nP n l := by
  have h1 := l9_le_nP hln
  have h2 : l ^ 2 ≤ l ^ 9 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 64 * l ≤ l ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hl
  omega
theorem B_big (hl : 1 ≤ l) (hln : l ^ 11 ≤ n) (hc : 2 ^ 40 < Nat.clog 2 n + 1) :
    2 ^ 1099 ≤ Params.BB n l := by
  have hL := log_big hc
  have h11 := log11 hl hln
  unfold Params.BB
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
theorem w_big (hl2 : 2 ^ 40 < l ^ 2) (hw : (10 * (Params.xx l + 1)) ^ 4 ≤ w) : 1200 ≤ w := by
  have h := xx20 hl2
  have : (210 : ℕ) ^ 4 ≤ (10 * (Params.xx l + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have : (210 : ℕ) ^ 4 = 1944810000 := by norm_num
  omega
theorem w_lin (hw : (10 * (Params.xx l + 1)) ^ 4 ≤ w) : 10 * (Params.xx l + 1) ≤ w :=
  (Nat.le_self_pow (by norm_num) _).trans hw
theorem pow_w (hl2 : 2 ^ 40 < l ^ 2) (hw : (10 * (Params.xx l + 1)) ^ 4 ≤ w) :
    2 ^ 1200 ≤ 2 ^ w :=
  Nat.pow_le_pow_right (by norm_num) (w_big hl2 hw)
theorem muP_eq : Params.muP l = 2 ^ (9 * Params.xx l + 2) := by
  unfold Params.muP Params.mu; rw [pow_add]; ring
theorem clog_mu : Nat.clog 2 (Params.muP l) = 9 * Params.xx l + 2 := by
  rw [muP_eq]; exact Nat.clog_pow 2 _ (by norm_num)
theorem mu_w (hw : (10 * (Params.xx l + 1)) ^ 4 ≤ w) : 32 * Params.muP l ≤ 2 ^ w := by
  rw [muP_eq, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by have := w_lin hw; omega)
theorem mb_le_mu : 2 * (l + 1) ≤ Params.muP l := by
  rw [muP_eq]
  have h1 : l + 1 ≤ 2 ^ (Params.xx l + 1) := Params.lt_two_pow_xx (l := l)
  calc 2 * (l + 1) ≤ 2 * 2 ^ (Params.xx l + 1) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (Params.xx l + 2) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (9 * Params.xx l + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
end num
theorem lt_st {a μ mb : ℕ} (h : a < 2 ^ 1090 * μ) : a < 2 ^ 1091 * μ + 3 * mb :=
  lt_of_lt_of_le h ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))).trans
    (Nat.le_add_right _ _))
theorem lt_SpP {a N n : ℕ} (h : a < 2 ^ 1100 * N) (hN : N ≤ n) : a < 2 ^ 1101 * n :=
  lt_of_lt_of_le h (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hN)
theorem lt_SpC {a N k : ℕ} (h : a < 2 ^ 1100 * N) : a < 2 ^ 1101 * N + k + 1 := by
  have : 2 ^ 1100 * N ≤ 2 ^ 1101 * N :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  generalize 2 ^ 1100 * N = A at *
  generalize 2 ^ 1101 * N = B at *
  omega
section cuck
theorem clog4 {w N : ℕ} (hN : 1 ≤ N) (hNw : 32 * N ≤ 2 ^ w) : Nat.clog 2 N + 4 < w := by
  have hw5 : 5 ≤ w := by
    by_contra h
    have : 2 ^ w ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have e : 2 ^ w = 2 ^ (w - 5) * 32 := by
    rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
  have : Nat.clog 2 N ≤ w - 5 := Nat.clog_le_of_le_pow (by omega)
  omega
variable {w : ℕ}
theorem cuck_inst (N l : ℕ) (hN : 2 ^ 1099 ≤ N) (hm : 4 * (l + 1) ≤ N) (hNw : 32 * N ≤ 2 ^ w) :
    ∃ (M : Machine w 960) (fuel : ℕ)
      (Rep : Oracle w → (Fin N → Elem w) → Regs w 960 → Mem w → Prop)
      (St : (Fin N → Option (Bins (Nat.clog 2 N + 4))) → Finset (Fin N)) (tb te : Trace)
      (LT : Bins (Nat.clog 2 N + 4) → Trace),
      CuckooSpec M id fuel (Nat.clog 2 N + 4) (4 * (l + 1)) l Rep St tb te LT ∧
      tb.length ≤ 2 ^ 1100 * (N * (Nat.clog 2 N + 1)) ∧
      te.length ≤ 2 ^ 1100 * (N * (Nat.clog 2 N + 1)) ∧
      (∀ b, (LT b).length = 24) ∧
      (∀ e ∈ tb, e.2 < 2 ^ 1100 * N) ∧ (∀ e ∈ te, e.2 < 2 ^ 1100 * N) ∧
      (∀ b, ∀ e ∈ LT b, e.2 < 2 ^ 1100 * N) ∧
      Nat.clog 2 N + 4 ≤ w ∧ 16 * N ≤ 2 ^ (Nat.clog 2 N + 4) := by
  have hbig : 2 ^ 1100 < 4 * N := by
    have : (2 : ℕ) ^ 1100 < 4 * 2 ^ 1099 := by norm_num
    omega
  have h := OptHT.cuckoo_x_spec w N l hNw hbig
  rw [min_eq_left hm] at h
  obtain ⟨M, fuel, Rep, St, tb, te, LT, hS, hb, he, hL, hA, hAL, -⟩ := h
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  refine ⟨M, fuel, Rep, St, tb, te, LT, hS, by rw [← Nat.mul_assoc]; exact hb,
    by rw [← Nat.mul_assoc]; exact he, hL, fun e h' => hA e (List.mem_append_left _ h'),
    fun e h' => hA e (List.mem_append_right _ h'), hAL,
    (clog4 hN1 hNw).le, ?_⟩
  have hc : N ≤ 2 ^ Nat.clog 2 N := Nat.le_pow_clog (by norm_num) N
  rw [pow_add]; omega
end cuck
end CombX.R2Pile
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombX.R2Inst
open OblivRAM OblivHT OblivHT2 OblivHTSpec CombX.R2Pile
variable {w : ℕ}
theorem mb_le_mu2 {l : ℕ} (hx : 1 ≤ Params.xx l) : 2 * (l + 1) ≤ Params.mu l := by
  have h1 : l + 1 ≤ 2 ^ (Params.xx l + 1) := Params.lt_two_pow_xx (l := l)
  unfold Params.mu
  calc 2 * (l + 1) ≤ 2 * 2 ^ (Params.xx l + 1) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (Params.xx l + 2) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (9 * Params.xx l) := Nat.pow_le_pow_right (by norm_num) (by omega)
theorem NC_le_n {n l : ℕ} (hl : 1 ≤ l) (hln : l ^ 11 ≤ n) (hx : 1 ≤ Params.xx l) :
    Params.BB n l * (2 * (l + 1)) ≤ n :=
  (Nat.mul_le_mul_left _ (mb_le_mu2 hx)).trans (Params.bmu_le hl hln)
end CombX.R2Inst
end
section
set_option autoImplicit false
namespace CombX.R2Scan
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.SecXComb OblivRAMLib2.SecX SmallX
open CombX.Scan
open OblivRAMLib2.ScanHT2 (scanHT scanTr MemInv Sub RegInv Mt U')
variable {w n : ℕ}
def layJ {j : ℕ} (hv : Fin n → Option (Bins j)) (l : Equiv.Perm (Fin n)) : Fin n → Option (Fin n) :=
  fun t => if (hv (l t)).isSome then some (l t) else none
def stpJ {j : ℕ} (_hv : Fin n → Option (Bins j)) (_l : Equiv.Perm (Fin n)) : Fin 0 → Option (Fin n) :=
  fun p => p.elim0
theorem layJ_valid {j : ℕ} (hv : Fin n → Option (Bins j)) (l : Equiv.Perm (Fin n)) :
    LayOK hv (layJ hv l) (stpJ hv l) := by
  refine ⟨?_, fun p => p.elim0, fun _ p => p.elim0, ?_⟩
  · intro t t' i h h'
    unfold layJ at h h'
    split_ifs at h h' <;> simp only [Option.some.injEq] at h h'
    exact l.injective (h.trans h'.symm)
  · intro i
    constructor
    · intro hi
      left
      refine ⟨l.symm i, ?_⟩
      unfold layJ; simp [hi]
    · rintro (⟨t, ht⟩ | ⟨p, -⟩)
      · unfold layJ at ht
        split_ifs at ht with hs
        · simp only [Option.some.injEq] at ht; rw [← ht]; exact hs
      · exact p.elim0
theorem layJ_equiv {j : ℕ} (γ : Equiv.Perm (Fin n)) (hv : Fin n → Option (Bins j))
    (l : Equiv.Perm (Fin n)) :
    layJ (hv ∘ γ) (actS γ l) = SmallX.relab γ (layJ hv l) ∧
      stpJ (hv ∘ γ) (actS γ l) = SmallX.relab γ (stpJ hv l) := by
  refine ⟨?_, funext fun p => p.elim0⟩
  funext t
  simp only [layJ, actS, SmallX.relab, Function.comp, Equiv.coe_mulLeft, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  split_ifs <;> rfl
variable (hw : 2 ≤ w) (hn : n < 2 ^ w)
include hw hn
theorem scan_specB2J (j : ℕ) :
    SpecB2 (scanHT w n) (4 * n + 2) j 0 n (fun O k => OblivHTSpec.hsh j (id O) k) (Equiv.Perm (Fin n))
      actS layJ stpJ (PMF.pure []) Unit (fun _ => PMF.pure ()) thS RepS (fun _ _ => True) []
      (fun _ => scanTr n) where
  valid := layJ_valid
  equiv := layJ_equiv
  theta := thS_ok
  build := by
    intro O I hI _
    set rB : Regs w 960 := Function.update (setIn (fun _ => Word.zero w) buildCmd) 2
      (OblivRAMLib2.ScanHT2.two w)
    refine ⟨(PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
      (fun π => (((π, (1 : Equiv.Perm (Fin 0))), ([] : Trace), rB, loadArr (I ∘ π)))), ?_, ?_, ?_⟩
    · simp only [OblivRAMLib2.ScanHT2.build_run hw hn, PMF.map_comp]
      exact PMF.bind_pure_comp _ _
    · rw [PMF.map_comp, uniform_pair_fin0, PMF.bind_map]
      simp only [PMF.pure_map, Function.comp]
      exact (PMF.bind_pure_comp _ _).symm
    · intro x hx
      rw [PMF.support_map] at hx
      obtain ⟨π, -, rfl⟩ := hx
      have hp : placedSet (stpJ (n := n) (hvec (fun k => OblivHTSpec.hsh j (id O) k) I) π) = ∅ := by
        ext i; rw [mem_placedSet]; simp only [Finset.notMem_empty, iff_false]
        rintro ⟨p, -⟩; exact p.elim0
      refine ⟨?_, OblivRAMLib2.SecX.fin0_eq _ _⟩
      simp only [hp]
      have hd : dropS (∅ : Finset (Fin n)) I = I := by funext i; simp [dropS]
      rw [hd]
      have hs : slotU (layJ (hvec (fun k => OblivHTSpec.hsh j (id O) k) I) π) I = I ∘ π := by
        funext t
        simp only [slotU, layJ, hvec, Option.isSome_map, Function.comp]
        rcases h : I (π t) with _ | kv
        · simp [h]
        · simp [h]
      refine ⟨OblivRAMLib2.ScanHT2.build_regInv hw hn, ⟨I ∘ π, ?_, fun t => Or.inr ?_⟩, ?_, ?_, hI⟩
      · rw [hs]; exact OblivRAMLib2.ScanHT2.loadArr_inv hw hn _
      · rw [hs]
      · exact (layJ_valid _ π).1
      · intro i hi
        refine ⟨π.symm i, ?_⟩
        simp [layJ, hvec, hi]
  stashEnc := fun _ _ _ _ _ _ _ _ _ i => i.elim0
  lookup := by
    intro O ℓ X r m k hR
    obtain ⟨⟨hP, hI, hF⟩, ⟨X0, hm, hs⟩, hinj, hcov, hd⟩ := hR
    obtain ⟨r', m', hrun, hP', hI', hF', hm', hA1, hA2⟩ :=
      OblivRAMLib2.ScanHT2.lookup_run hw hn O (some k) r m X0 (slotU ℓ X) hP hI hF hm hs
    refine ⟨r', m', hrun, ?_, rep_step O ℓ X r r' m m' (some k)
      ⟨⟨hP, hI, hF⟩, ⟨X0, hm, hs⟩, hinj, hcov, hd⟩ ⟨hP', hI', hF'⟩ X0 hs hm'⟩
    classical
    simp only [idealAnswer]
    split_ifs with hex
    · have hc := Classical.choose_spec (Classical.choose_spec hex)
      set i := Classical.choose hex
      obtain ⟨t, ht⟩ := hcov i (by rw [hc]; rfl)
      have hne : answer r' ≠ none := by
        intro hn0
        apply hA1.mp hn0
        exact ⟨t, k, _, rfl, by simp only [slotU, ht, Option.bind_some]; exact hc⟩
      obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hne
      obtain ⟨t', k', hk', hU⟩ := hA2 x hx
      simp only [Option.some.injEq] at hk'
      subst hk'
      simp only [slotU] at hU
      rcases hℓ : ℓ t' with _ | i'
      · rw [hℓ] at hU; cases hU
      · rw [hℓ, Option.bind_some] at hU
        have := hd _ _ _ _ _ hU hc
        rw [this, hc] at hU
        simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hU
        rw [hx, hU]
    · apply hA1.mpr
      rintro ⟨t, k', v, hk', hU⟩
      simp only [Option.some.injEq] at hk'
      subst hk'
      simp only [slotU] at hU
      rcases hℓ : ℓ t with _ | i'
      · rw [hℓ] at hU; cases hU
      · rw [hℓ, Option.bind_some] at hU
        exact hex ⟨i', v, hU⟩
  lookupNone := by
    intro O ℓ X r m hR
    obtain ⟨⟨hP, hI, hF⟩, ⟨X0, hm, hs⟩, hinj, hcov, hd⟩ := hR
    obtain ⟨r', m', hrun, hP', hI', hF', hm', hA1, -⟩ :=
      OblivRAMLib2.ScanHT2.lookup_run hw hn O none r m X0 (slotU ℓ X) hP hI hF hm hs
    refine ⟨fun _ => (r', m'), ?_, fun _ => ⟨?_, ?_⟩⟩
    · rw [hrun]
      show _ = PMF.map (Function.const _ (some (r', m', scanTr n))) _
      rw [PMF.map_const]
    · apply hA1.mpr
      rintro ⟨t, k, v, hk, -⟩; cases hk
    · have := rep_step O ℓ X r r' m m' none ⟨⟨hP, hI, hF⟩, ⟨X0, hm, hs⟩, hinj, hcov, hd⟩
        ⟨hP', hI', hF'⟩ X0 hs hm'
      have e : unvisited X [none] = X := by
        have := SmallX.unv_none X []
        rwa [OblivRAMLib2.ScanHT2.unvisited_nil] at this
      rwa [e] at this
  extract := by
    intro O ℓ X r m hR
    obtain ⟨-, ⟨X0, hm, hs⟩, -, -, -⟩ := hR
    refine ⟨fun _ => (Function.update (setIn r extractCmd) 2 (OblivRAMLib2.ScanHT2.two w), m),
      ?_, ?_⟩
    · rw [OblivRAMLib2.ScanHT2.extract_run hw hn, PMF.pure_map]
    · intro z _
      simp only
      rw [OblivRAMLib2.ScanHT2.readArr_eq hw hn X0 (slotU ℓ X) m hm hs]
      funext p
      simp only [outArr, thS, slotU]
      by_cases h : marks ℓ X p = true
      · rw [if_pos h, Option.bind_some]
      · rw [if_neg h]
        simp only [marks] at h
        simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
        rw [h]; rfl
theorem scan_binSpec (j s : ℕ) :
    OblivHTSpec.BinSpec (scanHT w n) id (4 * n + 2) j 0 s n (Equiv.Perm (Fin n)) actS layJ stpJ
      (PMF.pure []) Unit (fun _ => PMF.pure ()) thS RepS [] (fun _ => scanTr n) :=
  let S := scan_specB2J hw hn j
  ⟨S.valid, S.equiv, S.theta, fun O I hI _ => S.build O I hI trivial,
    fun O I hI _ => S.stashEnc O I hI trivial, S.lookup, S.lookupNone, S.extract,
    fun O ℓ X r m h => scanRep_zero O ℓ X r m h⟩
end CombX.R2Scan
end
section
set_option autoImplicit false
namespace CombX.R2Nil
open OblivRAM OblivHT OblivHT2 OblivHTSpec
variable {w : ℕ}
def nilM (w K : ℕ) : Machine w K :=
  ⟨fun r => if r 0 = Word.ofNat w 1 then .sample 1 Nat.one_pos (fun _ => Function.update r 0
    (Word.zero w)) else .halt⟩
theorem one_ne_zero' (hw : 1 ≤ w) : Word.ofNat w 1 ≠ Word.zero w := by
  intro h
  have := congrArg Fin.val h
  simp only [Word.zero, Word.ofNat] at this
  rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))] at this
  exact absurd this (by norm_num)
theorem two_ne_one (hw : 2 ≤ w) : Word.ofNat w 2 ≠ Word.ofNat w 1 := by
  intro h
  have := congrArg Fin.val h
  simp only [Word.ofNat] at this
  have h4 : 4 ≤ 2 ^ w := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact absurd this (by norm_num)
variable {K : ℕ}
theorem run_halt (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w) (h : r 0 ≠ Word.ofNat w 1) :
    (nilM w K).run O (f + 1) r m = PMF.pure (some (r, m, [])) := by
  have e : (nilM w K).step r = .halt := by simp only [nilM, if_neg h]
  rw [Machine.run, e]
theorem run_flag (hw : 1 ≤ w) (O : Oracle w) (f : ℕ) (r : Regs w K) (m : Mem w)
    (h : r 0 = Word.ofNat w 1) :
    (nilM w K).run O (f + 2) r m =
      PMF.pure (some (Function.update r 0 (Word.zero w), m, [])) := by
  have h2 : (Function.update r 0 (Word.zero w)) 0 ≠ Word.ofNat w 1 := by
    rw [Function.update_self]; exact (one_ne_zero' hw).symm
  have e : (nilM w K).step r =
      .sample 1 Nat.one_pos (fun _ => Function.update r 0 (Word.zero w)) := by
    simp only [nilM, if_pos h]
  rw [Machine.run, e]
  simp only [run_halt O f _ m h2]
  exact PMF.bind_const _ _
theorem setIn_0 (r : Regs w K) (x : Fin 3 → Word w) : setIn r x 0 = x 0 := by
  simp [setIn]
theorem answer_upd (hw : 1 ≤ w) (r : Regs w K) :
    answer (Function.update r 0 (Word.zero w)) = none := by
  unfold answer
  rw [Function.update_self, if_neg (one_ne_zero' hw).symm]
theorem dec_zero (hw : 1 ≤ w) : decElem (w := w) (fun _ => Word.zero w) = none := by
  unfold decElem; rw [if_neg (one_ne_zero' hw).symm]
variable {n : ℕ}
theorem ideal_empty (hn : n = 0) (X : Fin n → Elem w) (k : Word w) :
    idealAnswer X (some k) = none := by
  classical
  simp only [idealAnswer]
  rw [dif_neg]
  rintro ⟨i, -, -⟩; exact absurd i.2 (by omega)
theorem nil_spec (hw : 2 ≤ w) (hn : n = 0) (Hk : Oracle w → Oracle w) (j m s : ℕ) :
    CuckooSpec (nilM w K) Hk 2 j m s (fun _ (_ : Fin n → Elem w) _ _ => True) (fun _ => ∅)
      [] [] (fun _ => []) where
  equiv _ _ i := absurd i.2 (by omega)
  stash _ _ _ _ := ⟨by simp, by simp⟩
  build O I π _ _ := by
    have h0 : (setIn (fun _ => Word.zero w) buildCmd : Regs w K) 0 ≠ Word.ofNat w 1 := by
      rw [setIn_0]; exact (one_ne_zero' (by omega)).symm
    refine ⟨PMF.pure (setIn (fun _ => Word.zero w) buildCmd, loadArr (I ∘ π)), ?_, ?_⟩
    · rw [run_halt O 1 _ _ h0, PMF.pure_map]
    · intro x hx
      rw [PMF.mem_support_pure_iff] at hx
      subst hx
      refine ⟨trivial, fun _ => none, (fun _ _ _ h _ => by cases h), (fun i => ⟨by simp, ?_⟩), ?_⟩
      · rintro ⟨p, hp⟩; cases hp
      · funext i
        simp only [readArrAt, placeArr]
        have hz : (fun j : Fin 3 => loadArr (I ∘ π) (3 * n + 3 * i.val + j.val)) =
            fun _ => Word.zero w := by
          funext j
          unfold loadArr
          rw [dif_neg (by omega)]
        rw [hz, dec_zero (by omega)]
  lookup O X r m k c _ _ := by
    have h0 : (setIn r ![Word.ofNat w 1, k, c] : Regs w K) 0 = Word.ofNat w 1 := by
      rw [setIn_0]; rfl
    exact ⟨_, m, run_flag (by omega) O 0 _ m h0,
      by rw [answer_upd (by omega), ideal_empty hn], trivial⟩
  lookupNone O X r m _ := by
    have h0 : (setIn r (lookupCmd none) : Regs w K) 0 = Word.ofNat w 1 := by
      rw [setIn_0]; rfl
    refine ⟨fun _ => (Function.update (setIn r (lookupCmd none)) 0 (Word.zero w), m), ?_,
      fun _ => ⟨answer_upd (by omega) _, trivial⟩⟩
    rw [run_flag (by omega) O 0 _ m h0]
    exact (PMF.map_const _ _).symm
  extract O X r m _ := by
    have h0 : (setIn r extractCmd : Regs w K) 0 ≠ Word.ofNat w 1 := by
      rw [setIn_0]; exact two_ne_one hw
    refine ⟨_, m, run_halt O 1 _ m h0, ?_⟩
    funext i; exact absurd i.2 (by omega)
  regs _ _ _ _ _ := trivial
end CombX.R2Nil
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombX.R2Inst
open OblivRAM OblivHT OblivHT2 OblivHTSpec CombX.R2Pile
variable {w : ℕ}
theorem lt_st3 {a μ mb : ℕ} (h : a < 3 * μ) : a < 2 ^ 1091 * μ + 3 * mb :=
  lt_of_lt_of_le h ((Nat.mul_le_mul_right _ (by norm_num)).trans (Nat.le_add_right _ _))
end CombX.R2Inst
end
open OblivRAM OblivHT OblivHT2
section
set_option autoImplicit false
namespace CombXA.TraceXA
open OblivRAM OblivHT OblivHT2 OblivHTXA OblivRAMLib
open scoped ENNReal
variable {w K n : ℕ}
theorem outer_le_one {β : Type*} (p : PMF β) (s : Set β) : p.toOuterMeasure s ≤ 1 := by
  calc p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := (p.toOuterMeasure).mono (Set.subset_univ _)
    _ = 1 := by rw [PMF.toOuterMeasure_apply]; simp [PMF.tsum_coe]
theorem close_bind2 {A B γ : Type} (W : PMF A) (X : A → PMF B) (C D : A → B → PMF γ)
    (G : B → Prop) (h : ∀ a b, G b → C a b = D a b) :
    Close (W.bind fun a => (X a).bind (C a)) (W.bind fun a => (X a).bind (D a))
      (((W.bind X).toOuterMeasure {b | ¬ G b}).toReal) := by
  set J : PMF (A × B) := W.bind fun a => (X a).map fun b => (a, b) with hJ
  have e1 : ∀ E : A → B → PMF γ,
      (W.bind fun a => (X a).bind (E a)) = J.bind fun p => E p.1 p.2 := by
    intro E
    rw [hJ, PMF.bind_bind]
    refine congrArg (PMF.bind W) (funext fun a => ?_)
    rw [PMF.bind_map]; rfl
  have e2 : W.bind X = J.map Prod.snd := by
    rw [hJ, PMF.map_bind]
    refine congrArg (PMF.bind W) (funext fun a => ?_)
    rw [PMF.map_comp]
    exact (PMF.map_id _).symm
  rw [e1 C, e1 D, e2, PMF.toOuterMeasure_map_apply]
  exact CombX.GdLMass.close_good J (fun p => G p.2) _ _ (fun p hp => h p.1 p.2 hp)
theorem bind2_le {A B γ : Type} (W : PMF A) (X : A → PMF B) (C : A → B → PMF γ)
    (G : B → Prop) (F : Set γ) (h : ∀ a b, G b → (C a b).toOuterMeasure F = 0) :
    (W.bind fun a => (X a).bind (C a)).toOuterMeasure F ≤ (W.bind X).toOuterMeasure {b | ¬ G b} := by
  classical
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hb : G b
  · rw [h a b hb, mul_zero]; exact zero_le
  · rw [Set.indicator_of_mem (show b ∈ {b | ¬ G b} from hb)]
    calc X a b * (C a b).toOuterMeasure F ≤ X a b * 1 :=
          mul_le_mul_of_nonneg_left (outer_le_one _ _) zero_le
      _ = X a b := mul_one _
noncomputable def contA (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (ab : Trace → OblivHT.Adversary w n) (T : ℕ) :
    Option (Regs w K × Mem w × Trace) → PMF (Option (OutcomeX w n m₁ m₂))
  | none => PMF.pure none
  | some (r1, mem1, tb) =>
      (realLookupsX M fuel O (ab tb) (readArrAt (3 * n) m₁ mem1)
          (readArrAt (3 * n + 3 * m₁) m₂ mem1) T r1 mem1 []).bind fun
        | none => PMF.pure none
        | some (r2, mem2, h) =>
          (M.run O fuel (setIn r2 extractCmd) mem2).map fun
            | none => none
            | some (_, mem3, te) => some (tb, readArrAt (3 * n) m₁ mem1,
                readArrAt (3 * n + 3 * m₁) m₂ mem1, h, readArr n mem3, te)
theorem realWithXA_eq (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n) (T : ℕ) (π : Equiv.Perm (Fin n)) :
    realWithXA m₁ m₂ M fuel O I ab T π =
      (M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).bind
        (contA m₁ m₂ M fuel O ab T) := by
  unfold realWithXA
  congr 1
theorem contA_supp (m₁ m₂ : ℕ) (M : Machine w K) (fuel : ℕ) (O : Oracle w)
    (ab : Trace → OblivHT.Adversary w n) (T : ℕ) (r1 : Regs w K) (mem1 : Mem w) (t : Trace)
    (z : Option (OutcomeX w n m₁ m₂)) (hz : z ∈ (contA m₁ m₂ M fuel O ab T (some (r1, mem1, t))).support) :
    z = none ∨ ∃ x, z = some x ∧ x.1 = t := by
  simp only [contA] at hz
  rw [PMF.mem_support_bind_iff] at hz
  obtain ⟨u, -, hz⟩ := hz
  rcases u with _ | ⟨r2, mem2, h⟩
  · left; simpa using hz
  · simp only [PMF.support_map, Set.mem_image] at hz
    obtain ⟨v, -, rfl⟩ := hz
    rcases v with _ | ⟨r3, mem3, te⟩
    · left; rfl
    · right; exact ⟨_, rfl, rfl⟩
noncomputable def kXA {m₁ m₂ : ℕ} (κ : StashKernel w n m₁ m₂) (I : Fin n → Elem w)
    (ab : Trace → OblivHT.Adversary w n) (T : ℕ) (L : List Trace) :
    PMF (Option (OutcomeX w n m₁ m₂)) :=
  (κ I (queried (ab (L.getD 0 [])) (idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T []))
      (L.getD 0 []) (idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T [])).bind fun f =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin m₁))).bind fun (σ₁ : Equiv.Perm (Fin m₁)) =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin m₂))).bind fun (σ₂ : Equiv.Perm (Fin m₂)) =>
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map fun (σ : Equiv.Perm (Fin n)) =>
      some (L.getD 0 [], placeArr I f.1 ∘ ⇑σ₁, placeArr I f.2 ∘ ⇑σ₂,
        idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T [],
        tableOf I f (queried (ab (L.getD 0 []))
          (idealLookups (ab (L.getD 0 [])) (fun i => L.getD i []) T [])) ∘ ⇑σ,
        L.getD (T + 1) [])
theorem idealExpXA_eq {m₁ m₂ : ℕ} (Sim : ℕ → PMF (List Trace)) (κ : StashKernel w n m₁ m₂)
    (I : Fin n → Elem w) (ab : Trace → OblivHT.Adversary w n) (T : ℕ) :
    idealExpXA m₁ m₂ Sim κ I ab T = (Sim T).bind (kXA κ I ab T) := rfl
theorem kXA_supp {m₁ m₂ : ℕ} (κ : StashKernel w n m₁ m₂) (I : Fin n → Elem w)
    (ab : Trace → OblivHT.Adversary w n) (T : ℕ)
    (L : List Trace) (z : Option (OutcomeX w n m₁ m₂)) (hz : z ∈ (kXA κ I ab T L).support) :
    ∃ x, z = some x ∧ x.1 = L.getD 0 [] := by
  unfold kXA at hz
  simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hz
  obtain ⟨f, -, σ₁, -, σ₂, -, σ, -, rfl⟩ := hz
  exact ⟨_, rfl, rfl⟩
theorem kXA_tb {m₁ m₂ : ℕ} (κ : StashKernel w n m₁ m₂) (I : Fin n → Elem w)
    (ab : Trace → OblivHT.Adversary w n) (T : ℕ) (tb : Trace) (L : List Trace)
    (hL : L.getD 0 [] = tb) : kXA κ I (fun _ => ab tb) T L = kXA κ I ab T L := by
  unfold kXA; rw [hL]
open Classical in
theorem secureXA_of_trace {m₁ m₂ : ℕ} (M : Machine w K) (fuel : ℕ) (ε δ : ℝ) (tb : Trace)
    (hS : HTSecureX n m₁ m₂ M fuel ε)
    (hT : ∀ I : Fin n → Elem w, DistinctKeys I →
      (((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
          M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).toOuterMeasure
        {y | ¬ ∃ r m, y = some (r, m, tb)}).toReal ≤ δ) :
    HTSecureXA n m₁ m₂ M fuel (3 * ε + 2 * δ) := by
  obtain ⟨Sim, κ, hκ, hsec⟩ := hS
  refine ⟨Sim, κ, hκ, fun I ab T hI hv => ?_⟩
  have h0 : Close (realExpXA m₁ m₂ M fuel I (fun _ => ab tb) T)
      (idealExpXA m₁ m₂ Sim κ I (fun _ => ab tb) T) ε := by
    have h := hsec (ab tb) T (hv tb)
    have hIt := hI tb
    subst hIt
    exact h
  have hJ : DistinctKeys I := hI tb ▸ (hv tb).1
  have hBad := hT I hJ
  set uO := PMF.uniformOfFintype (Oracle w) with huO
  set uπ := PMF.uniformOfFintype (Equiv.Perm (Fin n)) with huπ
  have eR : ∀ ab' : Trace → OblivHT.Adversary w n, realExpXA m₁ m₂ M fuel I ab' T =
      uO.bind fun O => (uπ.bind fun π => M.run O fuel (setIn (fun _ => Word.zero w) buildCmd)
        (loadArr (I ∘ π))).bind (contA m₁ m₂ M fuel O ab' T) := by
    intro ab'
    unfold realExpXA
    refine congrArg (PMF.bind uO) (funext fun O => ?_)
    rw [PMF.bind_bind]
    refine congrArg (PMF.bind uπ) (funext fun π => ?_)
    exact realWithXA_eq m₁ m₂ M fuel O I ab' T π
  have hA : Close (realExpXA m₁ m₂ M fuel I ab T)
      (realExpXA m₁ m₂ M fuel I (fun _ => ab tb) T) δ := by
    rw [eR, eR]
    refine close_mono (close_bind2 uO _ _ _ (fun y => ∃ r m, y = some (r, m, tb)) ?_) hBad
    rintro O y ⟨r, m, rfl⟩
    rfl
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) (h0 ∅)
  have hδ0 : 0 ≤ δ := le_trans ENNReal.toReal_nonneg hBad
  set R0 := realExpXA m₁ m₂ M fuel I (fun _ => ab tb) T with hR0
  set D0 := idealExpXA m₁ m₂ Sim κ I (fun _ => ab tb) T with hD0
  set E : Set (Option (OutcomeX w n m₁ m₂)) := {z | ∃ x, z = some x ∧ x.1 = tb} with hE
  set F : Set (Option (OutcomeX w n m₁ m₂)) := {z | ∃ x, z = some x ∧ x.1 ≠ tb} with hF
  have hD0none : D0.toOuterMeasure {none} = 0 := by
    rw [hD0, idealExpXA_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro z hz hzn
    rw [PMF.mem_support_bind_iff] at hz
    obtain ⟨L, -, hz⟩ := hz
    obtain ⟨x, rfl, -⟩ := kXA_supp κ I _ T L z hz
    simp at hzn
  have hR0none : (R0.toOuterMeasure {none}).toReal ≤ ε := by
    have h := h0 {none}
    rw [hD0none, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at h
    exact h
  have hR0F : R0.toOuterMeasure F ≤ (uO.bind fun O => uπ.bind fun π =>
      M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).toOuterMeasure
        {y | ¬ ∃ r m, y = some (r, m, tb)} := by
    rw [hR0, eR]
    refine bind2_le uO _ _ (fun y => ∃ r m, y = some (r, m, tb)) F (fun O y hy => ?_)
    obtain ⟨r, m, rfl⟩ := hy
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    intro z hz hzF
    obtain ⟨x', hx', hne⟩ := hzF
    rcases contA_supp m₁ m₂ M fuel O _ T r m tb z hz with h | ⟨x, h, hx⟩
    · rw [h] at hx'; cases hx'
    · rw [h] at hx'; cases hx'; exact hne hx
  have hEc : Eᶜ ⊆ {none} ∪ F := by
    intro z hz
    rcases z with _ | x
    · left; rfl
    · right; exact ⟨x, rfl, fun h => hz ⟨x, rfl, h⟩⟩
  have hfin : ∀ (p : PMF (Option (OutcomeX w n m₁ m₂))) (s : Set _), p.toOuterMeasure s ≠ ⊤ :=
    fun p s => ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one p s)
  have hR0E : (R0.toOuterMeasure Eᶜ).toReal ≤ ε + δ := by
    have h1 : R0.toOuterMeasure Eᶜ ≤ R0.toOuterMeasure {none} +
        (uO.bind fun O => uπ.bind fun π =>
          M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).toOuterMeasure
            {y | ¬ ∃ r m, y = some (r, m, tb)} :=
      le_trans ((R0.toOuterMeasure).mono hEc)
        (le_trans (MeasureTheory.measure_union_le _ _) (add_le_add le_rfl hR0F))
    have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _ _,
      ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _)⟩) h1
    rw [ENNReal.toReal_add (hfin _ _) (ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one _ _))] at h2
    linarith
  have hD0E : (D0.toOuterMeasure Eᶜ).toReal ≤ 2 * ε + δ := by
    have h := h0 Eᶜ
    rw [abs_le] at h
    linarith [h.1]
  have hSimF : ((Sim T).toOuterMeasure {L | ¬ L.getD 0 [] = tb}).toReal ≤
      (D0.toOuterMeasure Eᶜ).toReal := by
    refine ENNReal.toReal_mono (hfin _ _) ?_
    rw [hD0, idealExpXA_eq, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    refine ENNReal.tsum_le_tsum fun L => ?_
    by_cases hL : L.getD 0 [] = tb
    · rw [Set.indicator_of_notMem (show L ∉ {L : List Trace | ¬ L.getD 0 [] = tb} from
        fun h => h hL)]
      exact zero_le
    · rw [Set.indicator_of_mem (show L ∈ {L : List Trace | ¬ L.getD 0 [] = tb} from hL)]
      have h1 : (kXA κ I (fun _ => ab tb) T L).toOuterMeasure Eᶜ = 1 := by
        rw [PMF.toOuterMeasure_apply_eq_one_iff]
        intro z hz hzE
        obtain ⟨x, rfl, hx⟩ := kXA_supp κ I _ T L z hz
        obtain ⟨x', hx', h1⟩ := hzE
        cases hx'
        exact hL (hx.symm.trans h1)
      rw [h1, mul_one]
  have hC : Close D0 (idealExpXA m₁ m₂ Sim κ I ab T)
      ((Sim T).toOuterMeasure {L | ¬ L.getD 0 [] = tb}).toReal := by
    rw [hD0, idealExpXA_eq, idealExpXA_eq]
    exact CombX.GdLMass.close_good (Sim T) (fun L => L.getD 0 [] = tb) _ _
      (fun L hL => kXA_tb κ I ab T tb L hL)
  refine close_mono (close_trans hA (close_trans h0 hC)) ?_
  linarith
end CombXA.TraceXA
end
section
set_option autoImplicit false
namespace CombXA.CkxLA
open OblivRAM OblivHT OblivHT2 OblivRAMLib OblivRAMLib2.CkxM OblivRAMLib2.CkShrink
open OblivRAMLib2.Embed3 OblivRAMLib2.Retag OblivRAMLib2.SecX
def BuildTr {w K : ℕ} (n : ℕ) (M : Machine w K) (fuel : ℕ) (tb : Trace) (δ : ℝ) : Prop :=
  ∀ I : Fin n → Elem w, DistinctKeys I →
    (((PMF.uniformOfFintype (Oracle w)).bind fun O =>
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
          M.run O fuel (setIn (fun _ => Word.zero w) buildCmd) (loadArr (I ∘ π))).toOuterMeasure
        {y | ¬ ∃ r m, y = some (r, m, tb)}).toReal ≤ δ
end CombXA.CkxLA
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombXA.R2AllA
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.Ctl OblivRAMLib2.Retag CombX.R2Q CombX.R2QW
open CombX CombX.R2Inst OblivHTXA
variable {w : ℕ}
section all
variable (d : Inp w)
  {jP sP : ℕ}
  {RepP : Oracle w → (Fin (d.n - d.nK) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (d.n - d.nK) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (d.n - d.nK))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  {jB s L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin d.μ) → Equiv.Perm Λ}
  {lay : (Fin d.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin d.μ)}
  {stp : (Fin d.μ → Option (OblivHTSpec.Bins jB)) → Λ → Fin d.mb → Option (Fin d.μ)}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin d.μ → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin d.μ)) → (Fin d.μ → Elem w) → Regs w 960 → Mem w → Prop}
  {teB : Trace} {LTB : OblivHTSpec.Bins jB → Trace}
  {jC sC : ℕ} {RepC : Oracle w → (Fin (d.B * d.mb) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (d.B * d.mb) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (d.B * d.mb))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
open Classical in
theorem triple_instA (hCd : d.C = Cb d.n d.l) (hCl : d.Cl = 2 ^ 1139)
    (hl : 64 ≤ d.l) (hln : d.l ^ 11 ≤ d.n)
    (hmb : d.mb = 2 * (d.l + 1) ∨ d.mb = 0)
    (hw : 16 ≤ w) (hnw : 32 * d.n ≤ 2 ^ w) (hW : 2 ^ 1200 ≤ 2 ^ w) (hτ : d.τ < 2 ^ w)
    (SP : OblivHTSpec.CuckooSpec d.MP (fun O => O ∘ tagF d.τ 2) d.fuP jP d.m d.l RepP StP tbP
      teP LTP)
    (S : OblivHTSpec.BinSpec d.MB (fun O => O ∘ tagF d.τ 4) d.fuB jB d.mb d.l L Λ act lay stp ν
      Z κE θ' Rep teB LTB)
    (SC0 : OblivHTSpec.CuckooSpec d.MC (fun O => O ∘ tagF d.τ 6) d.fuC0 jC d.m d.l RepC StC tb
      teC LTC)
    (hQP : QueriesWithin d.MP d.τ 2 2) (hQB : QueriesWithin d.MB d.τ 4 2)
    (hQC : QueriesWithin d.MC d.τ 6 2)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < d.SpP) (haB : ∀ b, ∀ e ∈ LTB b, e.2 < d.st)
    (haC : ∀ c, ∀ e ∈ LTC c, e.2 < d.SpC)
    (hbL : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ 2 ^ 1139)
    (htP : ∀ a ∈ teP, a.2 < d.SpP) (htB : ∀ a ∈ teB, a.2 < d.st) (htC : ∀ a ∈ teC, a.2 < d.SpC)
    (hlP : teP.length ≤ 2 ^ 1100 * (d.nP * (Nat.clog 2 d.nP + 1)))
    (hlB : teB.length ≤ 2 ^ 1090 * d.μ)
    (hlC : teC.length ≤ 2 ^ 1100 * (d.NC * (Nat.clog 2 d.NC + 1)))
    (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < d.st) ∧ tr.length ≤ 2 ^ 1090 * d.μ)
    (htbP : ∀ e ∈ tbP, e.2 < d.SpP) (htb : ∀ e ∈ tb, e.2 < d.SpC)
    (hlbP : tbP.length ≤ 2 ^ 1100 * (d.nP * (Nat.clog 2 d.nP + 1)))
    (hlb : tb.length ≤ 2 ^ 1100 * (d.NC * (Nat.clog 2 d.NC + 1)))
    (hjP : jP ≤ w) (hmP : 16 * (d.n - d.nK) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hmB : 16 * d.μ ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hmC : 16 * (d.B * d.mb) ≤ 2 ^ jC) :
    QueriesWithin (gM (PO d.o) dn (cmOf d.o) d.o.Sm (ctlO d.o)) d.τ 0 (2 ^ w) ∧
    HTCostX d.n d.m d.m (gM (PO d.o) dn (cmOf d.o) d.o.Sm (ctlO d.o)) (1 + F100 d.g)
      (2 ^ 1140 * d.n * (1 + (Nat.clog 2 d.n : ℝ) / (d.l : ℝ) ^ 2)) (2 ^ 1140)
      (2 ^ 1140 * d.n * (1 + (Nat.clog 2 d.n : ℝ) / (d.l : ℝ) ^ 2)) (2 ^ 1140 * d.n) ∧
    HTSecureXA d.n d.m d.m (gM (PO d.o) dn (cmOf d.o) d.o.Sm (ctlO d.o)) (1 + F100 d.g)
      ((d.n : ℝ) ^ 2 * ((d.l : ℝ) ^ ((d.l : ℝ) / 2))⁻¹) := by
  obtain ⟨nP1, mP1⟩ := q_facts d hw hτ (by norm_num) hQP
  obtain ⟨nB1, mB1⟩ := q_facts d hw hτ (by norm_num) hQB
  obtain ⟨nC1, mC1⟩ := q_facts d hw hτ (by norm_num) hQC
  have hn1 := n_pos d hl hln
  have hB := B_le_n d hl hln
  have hC : d.C < 2 ^ w * 2 ^ w := by rw [hCd]; exact Cb_lt d.n d.l hnw hW
  have hCl' : d.Cl < 2 ^ w * 2 ^ w := by
    rw [hCl]
    have h1 : (2 : ℕ) ^ 1139 < 2 ^ w := lt_of_lt_of_le (by norm_num) hW
    have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    calc (2 : ℕ) ^ 1139 < 2 ^ w := h1
      _ = 2 ^ w * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_left _ h2
  have hR : 18 * d.n + d.B ≤ d.C := by rw [hCd]; unfold Cb; omega
  have hk := ogok d hl hln hmb hw hnw hC hCl' hR
  refine ⟨queriesWithin_gM d.o hτ rfl rfl mP1 mB1 mC1 mP1 mB1 mC1, ?_, ?_⟩
  · refine CombX.CostG.costX_of_guard d.o hk (1 + F100 d.g) _ _ _ _ ?_ ?_ ?_ (le_of_eq rfl)
    · show ((d.C : ℕ) : ℝ) ≤ _
      rw [hCd]; exact Cb_real d.n d.l (by omega)
    · show ((d.Cl : ℕ) : ℝ) ≤ _
      rw [hCl]; push_cast; norm_num
    · show ((d.C : ℕ) : ℝ) ≤ _
      rw [hCd]; exact Cb_real d.n d.l (by omega)
  · have hbL' : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ d.Cl := by
      rw [hCl]; exact hbL
    refine OptHT.comb_secure_inst_xa d hl hln hmb hw hnw hW hC hCl' hR SP S SC0 nP1 nB1 nC1 haP haB haC hbL'
      htP htB htC ?_ (2 ^ 1090 * d.μ) hν htbP htb ?_ hjP hmP hjB hmB hjC hmC
    · rw [hCd]; exact hcn_of d hl hln hmb hlP hlB hlC
    · rw [hCd]; exact hb_of d hl hln hmb hlbP le_rfl hlb
end all
end CombXA.R2AllA
end
section
set_option autoImplicit false
set_option exponentiation.threshold 2000
namespace CombXA.R2CoreA
open OblivRAM OblivHT OblivHT2 OblivHTXA
def ConclA (w n lam : ℕ) : Prop :=
  ∃ (M : ℕ → Machine w 990) (fuel : ℕ), ∀ τ : ℕ, τ < 2 ^ w →
    QueriesWithin (M τ) τ 0 (2 ^ w) ∧
    HTCostX n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
      (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
      (2 ^ 1140)
      (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
      (2 ^ 1140 * n) ∧
    HTSecureXA n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
      ((n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹)
def CoreStmtA : Prop :=
  ∀ (w n lam : ℕ), 2 ^ 16 ≤ lam → (Nat.log 2 lam) ^ 11 ≤ n → 32 * n ≤ 2 ^ w →
    (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w →
    (n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹ < 1 →
    2 ^ 40 < Nat.clog 2 n + 1 → 2 ^ 40 < (Nat.log 2 lam) ^ 2 →
    ConclA w n lam
variable {w : ℕ}
section G
open OblivRAM OblivHT OblivHT2 OblivRAMLib CombX.BuildG CombX.ExtG CombX.OutM CombX.Look CombX.Ctl OblivRAMLib2.Retag CombX.R2Q CombX.R2QW
open CombX CombX.R2Inst
section gen
variable (n l mb : ℕ) {MP0 MB0 MC0 : Machine w 960} {fuP fuB fuC0 : ℕ}
  {jP : ℕ}
  {RepP : Oracle w → (Fin (n - Params.nK n l) → Elem w) → Regs w 960 → Mem w → Prop}
  {StP : (Fin (n - Params.nK n l) → Option (OblivHTSpec.Bins jP)) → Finset (Fin (n - Params.nK n l))}
  {tbP teP : Trace} {LTP : OblivHTSpec.Bins jP → Trace}
  {jB L : ℕ} {Λ : Type} [iF : Fintype Λ] [iN : Nonempty Λ]
  {act : Equiv.Perm (Fin (Params.muP l)) → Equiv.Perm Λ}
  {lay : (Fin (Params.muP l) → Option (OblivHTSpec.Bins jB)) → Λ → Fin L → Option (Fin (Params.muP l))}
  {stp : (Fin (Params.muP l) → Option (OblivHTSpec.Bins jB)) → Λ → Fin mb → Option (Fin (Params.muP l))}
  {ν : PMF Trace} {Z : Type} {κE : (Fin L → Bool) → PMF Z}
  {θ' : (Fin L → Bool) → Z → Fin (Params.muP l) → Option (Fin L)}
  {Rep : Oracle w → (Fin L → Option (Fin (Params.muP l))) → (Fin (Params.muP l) → Elem w) →
    Regs w 960 → Mem w → Prop}
  {teB : Trace} {LTB : OblivHTSpec.Bins jB → Trace}
  {jC : ℕ} {RepC : Oracle w → (Fin (Params.BB n l * mb) → Elem w) → Regs w 960 → Mem w → Prop}
  {StC : (Fin (Params.BB n l * mb) → Option (OblivHTSpec.Bins jC)) → Finset (Fin (Params.BB n l * mb))}
  {tb teC : Trace} {LTC : OblivHTSpec.Bins jC → Trace}
open Classical in
theorem concl_ofA (lam : ℕ) (hlam : Nat.log 2 lam = l)
    (hl : 64 ≤ l) (hln : l ^ 11 ≤ n) (hmb : mb = 2 * (l + 1) ∨ mb = 0)
    (hw : 16 ≤ w) (hnw : 32 * n ≤ 2 ^ w) (hW : 2 ^ 1200 ≤ 2 ^ w)
    (SP : OblivHTSpec.CuckooSpec MP0 id fuP jP (4 * (l + 1)) l RepP StP tbP teP LTP)
    (S : OblivHTSpec.BinSpec MB0 id fuB jB mb l L Λ act lay stp ν Z κE θ' Rep teB LTB)
    (SC : OblivHTSpec.CuckooSpec MC0 id fuC0 jC (4 * (l + 1)) l RepC StC tb teC LTC)
    (haP : ∀ a, ∀ e ∈ LTP a, e.2 < 2 ^ 1101 * n)
    (haB : ∀ b, ∀ e ∈ LTB b, e.2 < 2 ^ 1091 * Params.muP l + 3 * mb)
    (haC : ∀ c, ∀ e ∈ LTC c, e.2 < 2 ^ 1101 * (Params.BB n l * mb) + 3 * (4 * (l + 1)) + 1)
    (hbL : ∀ a b c, (LTP a).length + (LTB b).length + (LTC c).length ≤ 2 ^ 1139)
    (htP : ∀ a ∈ teP, a.2 < 2 ^ 1101 * n)
    (htB : ∀ a ∈ teB, a.2 < 2 ^ 1091 * Params.muP l + 3 * mb)
    (htC : ∀ a ∈ teC, a.2 < 2 ^ 1101 * (Params.BB n l * mb) + 3 * (4 * (l + 1)) + 1)
    (hlP : teP.length ≤ 2 ^ 1100 * (Params.nP n l * (Nat.clog 2 (Params.nP n l) + 1)))
    (hlB : teB.length ≤ 2 ^ 1090 * Params.muP l)
    (hlC : teC.length ≤ 2 ^ 1100 * (Params.BB n l * mb * (Nat.clog 2 (Params.BB n l * mb) + 1)))
    (hν : ∀ tr ∈ ν.support, (∀ e ∈ tr, e.2 < 2 ^ 1091 * Params.muP l + 3 * mb) ∧
      tr.length ≤ 2 ^ 1090 * Params.muP l)
    (htbP : ∀ e ∈ tbP, e.2 < 2 ^ 1101 * n)
    (htb : ∀ e ∈ tb, e.2 < 2 ^ 1101 * (Params.BB n l * mb) + 3 * (4 * (l + 1)) + 1)
    (hlbP : tbP.length ≤ 2 ^ 1100 * (Params.nP n l * (Nat.clog 2 (Params.nP n l) + 1)))
    (hlb : tb.length ≤ 2 ^ 1100 * (Params.BB n l * mb * (Nat.clog 2 (Params.BB n l * mb) + 1)))
    (hjP : jP ≤ w) (hmP : 16 * (n - Params.nK n l) ≤ 2 ^ jP)
    (hjB : jB ≤ w) (hmB : 16 * Params.muP l ≤ 2 ^ jB)
    (hjC : jC ≤ w) (hmC : 16 * (Params.BB n l * mb) ≤ 2 ^ jC) :
    ConclA w n lam := by
  subst hlam
  refine ⟨fun τ => gM (PO (mkInp n (Nat.log 2 lam) τ mb MP0 MB0 MC0 fuP fuB fuC0).o) dn
      (cmOf (mkInp n (Nat.log 2 lam) τ mb MP0 MB0 MC0 fuP fuB fuC0).o)
      (mkInp n (Nat.log 2 lam) τ mb MP0 MB0 MC0 fuP fuB fuC0).o.Sm
      (ctlO (mkInp n (Nat.log 2 lam) τ mb MP0 MB0 MC0 fuP fuB fuC0).o),
    1 + F100 (mkInp n (Nat.log 2 lam) 0 mb MP0 MB0 MC0 fuP fuB fuC0).g, fun τ hτ => ?_⟩
  rw [← fuel_tau n (Nat.log 2 lam) mb τ]
  have h2 : ∀ b, b ≤ 6 → b + 2 ≤ 2 ^ w := by
    intro b hb
    have : (2 : ℕ) ^ 16 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    have : (2 : ℕ) ^ 16 = 65536 := by norm_num
    omega
  exact CombXA.R2AllA.triple_instA (mkInp n (Nat.log 2 lam) τ mb MP0 MB0 MC0 fuP fuB fuC0) rfl rfl hl hln hmb
    hw hnw hW hτ (CombX.SpecRetag.cuckoo_retag (tagF τ 2) SP)
    (CombX.SpecRetag.bin_retag (tagF τ 4) S) (CombX.SpecRetag.cuckoo_retag (tagF τ 6) SC)
    (queriesWithin_retag τ 2 hτ (h2 2 (by norm_num)) MP0)
    (queriesWithin_retag τ 4 hτ (h2 4 (by norm_num)) MB0)
    (queriesWithin_retag τ 6 hτ (h2 6 (by norm_num)) MC0)
    haP haB haC hbL htP htB htC hlP hlB hlC hν htbP htb hlbP hlb hjP hmP hjB hmB hjC hmC
end gen
end G
section B
open OblivRAM OblivHT OblivHT2 OblivHTSpec CombX.R2Pile
open CombX CombX.R2Inst
theorem concl_R2bA (n l lam : ℕ) (hlam : Nat.log 2 lam = l) (hln : l ^ 11 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) (hw : (10 * (Params.xx l + 1)) ^ 4 ≤ w)
    (hc : 2 ^ 40 < Nat.clog 2 n + 1) (hl2 : 2 ^ 40 < l ^ 2) (hx : 121 ≤ Params.xx l) :
    ConclA w n lam := by
  have hl := l64 hl2
  have hl1 : 1 ≤ l := by omega
  have hw16 : 16 ≤ w := by have := w_big hl2 hw; omega
  have hPn : n - Params.nK n l ≤ n := Nat.sub_le _ _
  obtain ⟨MP0, fuP, RepP, StP, tbP, teP, LTP, SP, hbP, heP, hLP, hAbP, hAeP, hALP, hjP, hmP⟩ :=
    cuck_inst (w := w) (n - Params.nK n l) l (by rw [nK_eq']; exact nP_big hl1 hln hc)
      (by rw [nK_eq']; exact m_le_nP hl hln) (by omega)
  have hcm : Nat.clog 2 (Params.muP l) = 9 * Params.xx l + 2 := clog_mu
  have hμw := mu_w hw
  have hμ1 : 1 ≤ Params.muP l := by have := mb_le_mu (l := l); omega
  have hB := OptHT.small_x_spec w (Params.muP l) l
    (by rw [hcm]; exact le_trans (Nat.pow_le_pow_left (by omega) 4) hw) hμw (by rw [hcm]; omega)
  rw [min_eq_left mb_le_mu] at hB
  obtain ⟨MB0, fuB, Λ, iF, iN, act, lay, stp, ν, Z, κE, θ', Rep, teB, LTB, S, hν, hteL, hteA,
    hLB, -⟩ := hB
  have hBb := B_big hl1 hln hc
  obtain ⟨MC0, fuC0, RepC, StC, tb, teC, LTC, SC, hbC, heC, hLC, hAbC, hAeC, hALC, hjC, hmC⟩ :=
    cuck_inst (w := w) (Params.BB n l * (2 * (l + 1))) l
      (le_trans hBb (Nat.le_mul_of_pos_right _ (by omega)))
      (by
        have : 2 ≤ Params.BB n l := le_trans (by norm_num) hBb
        calc 4 * (l + 1) = 2 * (2 * (l + 1)) := by ring
          _ ≤ Params.BB n l * (2 * (l + 1)) := Nat.mul_le_mul_right _ this)
      (by have := NC_le_n hl1 hln (by omega); omega)
  have hcw := clog4 hμ1 hμw
  have hcμ : Params.muP l ≤ 2 ^ Nat.clog 2 (Params.muP l) := Nat.le_pow_clog (by norm_num) _
  exact concl_ofA n l (2 * (l + 1)) lam hlam hl hln (Or.inl rfl) hw16 hnw (pow_w hl2 hw) SP S SC
    (fun a e he => lt_SpP (hALP a e he) hPn) (fun b e he => lt_st ((hLB b).2 e he))
    (fun c e he => lt_SpC (hALC c e he))
    (by intro a b c; rw [hLP a, (hLB b).1, hLC c]; norm_num)
    (fun a ha => lt_SpP (hAeP a ha) hPn) (fun a ha => lt_st (hteA a ha))
    (fun a ha => lt_SpC (hAeC a ha))
    (by rw [← nK_eq']; exact heP) hteL heC
    (fun tr htr => ⟨fun e he => lt_st ((hν tr htr).2 e he), (hν tr htr).1⟩)
    (fun e he => lt_SpP (hAbP e he) hPn) (fun e he => lt_SpC (hAbC e he))
    (by rw [← nK_eq']; exact hbP) hbC hjP hmP hcw.le (by rw [pow_add]; omega) hjC hmC
end B
section S
open OblivRAM OblivHT OblivHT2 OblivHTSpec CombX.R2Pile
open CombX CombX.R2Inst
theorem concl_R2sA (n l lam : ℕ) (hlam : Nat.log 2 lam = l) (hln : l ^ 11 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) (hw : (10 * (Params.xx l + 1)) ^ 4 ≤ w)
    (hc : 2 ^ 40 < Nat.clog 2 n + 1) (hl2 : 2 ^ 40 < l ^ 2) (hx : Params.xx l ≤ 120) :
    ConclA w n lam := by
  have hl := l64 hl2
  have hl1 : 1 ≤ l := by omega
  have hw16 : 16 ≤ w := by have := w_big hl2 hw; omega
  have hPn : n - Params.nK n l ≤ n := Nat.sub_le _ _
  obtain ⟨MP0, fuP, RepP, StP, tbP, teP, LTP, SP, hbP, heP, hLP, hAbP, hAeP, hALP, hjP, hmP⟩ :=
    cuck_inst (w := w) (n - Params.nK n l) l (by rw [nK_eq']; exact nP_big hl1 hln hc)
      (by rw [nK_eq']; exact m_le_nP hl hln) (by omega)
  have hμw := mu_w hw
  have hμ1 : 1 ≤ Params.muP l := by have := mb_le_mu (l := l); omega
  have hμlt : Params.muP l < 2 ^ w := by omega
  have S := CombX.R2Scan.scan_binSpec (w := w) (n := Params.muP l) (by omega) hμlt
    (Nat.clog 2 (Params.muP l) + 4) l
  have SC := CombX.R2Nil.nil_spec (w := w) (K := 960) (n := Params.BB n l * 0) (by omega)
    (by simp) id 4 (4 * (l + 1)) l
  have hcw := clog4 hμ1 hμw
  have hcμ : Params.muP l ≤ 2 ^ Nat.clog 2 (Params.muP l) := Nat.le_pow_clog (by norm_num) _
  have hμs : Params.muP l ≤ 2 ^ 1082 := by
    rw [muP_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact concl_ofA n l 0 lam hlam hl hln (Or.inr rfl) hw16 hnw (pow_w hl2 hw) SP S SC
    (fun a e he => lt_SpP (hALP a e he) hPn)
    (fun b e he => lt_st3 (OblivRAMLib2.ScanX.scanTr_lt e he))
    (fun c e he => by simp at he)
    (by
      intro a b c
      rw [hLP a, OblivRAMLib2.ScanHT2.scanTr_length, List.length_nil, Nat.add_zero]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hμs) 24).trans (by norm_num))
    (fun a ha => lt_SpP (hAeP a ha) hPn) (fun a ha => by simp at ha)
    (fun a ha => by simp at ha)
    (by rw [← nK_eq']; exact heP) (Nat.zero_le _) (Nat.zero_le _)
    (by
      intro tr htr
      rw [PMF.support_pure, Set.mem_singleton_iff] at htr
      subst htr
      simp)
    (fun e he => lt_SpP (hAbP e he) hPn) (fun e he => by simp at he)
    (by rw [← nK_eq']; exact hbP) (Nat.zero_le _) hjP hmP hcw.le (by rw [pow_add]; omega)
    (by omega) (by simp)
end S
theorem coreA : CoreStmtA := by
  intro w n lam _ hn hnw hw _ hc hl2
  by_cases hx : 121 ≤ CombX.Params.xx (Nat.log 2 lam)
  · exact concl_R2bA n (Nat.log 2 lam) lam rfl hn hnw hw hc hl2 hx
  · exact concl_R2sA n (Nat.log 2 lam) lam rfl hn hnw hw hc hl2 (by omega)
end CombXA.R2CoreA
end
section
set_option autoImplicit false
namespace CombXA.RegimesA
open OblivRAM OblivHT OblivHT2 CombX.Wrap CombX.Regimes OblivHTXA CombXA.R2CoreA
theorem regime0A (w n m₁ m₂ : ℕ) (Cb Cl Ce : ℝ) (Sp : ℕ) (ε : ℝ) (hCb : 0 ≤ Cb) (hCl : 0 ≤ Cl)
    (hCe : 0 ≤ Ce) (hε : 1 ≤ ε) :
    ∃ (M : ℕ → Machine w 990) (fuel : ℕ), ∀ τ : ℕ, τ < 2 ^ w →
      QueriesWithin (M τ) τ 0 (2 ^ w) ∧ HTCostX n m₁ m₂ (M τ) fuel Cb Cl Ce Sp ∧
      HTSecureXA n m₁ m₂ (M τ) fuel ε := by
  refine ⟨fun _ => haltM w 990, 1, fun τ _ => ⟨?_, ?_, ?_⟩⟩
  · intro r x nx h; cases h
  · intro O a T π x hx
    unfold realWithX at hx
    simp only [run_haltM, PMF.pure_bind] at hx
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    obtain ⟨r', h', rfl, hh'⟩ := lookups_haltM O a _ _ T _ _ [] y hy
    simp only [run_haltM, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff,
      Option.some.injEq] at hx
    subst hx
    refine ⟨by simpa using hCb, fun p hp => ?_, by simpa using hCe, fun e he => ?_⟩
    · simp only [List.nil_append] at hp; rw [hh' p hp]; simpa using hCl
    · simp only [List.nil_append, List.append_nil, List.mem_flatMap] at he
      obtain ⟨p, hp, he⟩ := he
      rw [hh' p hp] at he; cases he
  · exact ⟨fun _ => PMF.pure [], OblivRAMLib2.Lift.kap0 m₁ m₂, OblivRAMLib2.Lift.kap0_ok m₁ m₂,
      fun I ab T _ _ => close_of_one_le _ _ ε hε⟩
def R1StmtA : Prop :=
  ∀ (w n lam : ℕ), 2 ^ 16 ≤ lam → (Nat.log 2 lam) ^ 11 ≤ n → 32 * n ≤ 2 ^ w → 1 ≤ w →
    (Nat.clog 2 n + 1 ≤ 2 ^ 40 ∨ (Nat.log 2 lam) ^ 2 ≤ 2 ^ 40) → ConclA w n lam
theorem comb_ht_xa_of_core (hcore : CoreStmtA) (hr1 : R1StmtA) (w n lam : ℕ) (hlam : 2 ^ 16 ≤ lam)
    (hn : (Nat.log 2 lam) ^ 11 ≤ n) (hnw : 32 * n ≤ 2 ^ w)
    (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) : ConclA w n lam := by
  have hw1 : 1 ≤ w := le_trans (Nat.one_le_pow _ _ (by omega)) hw
  by_cases h0 : (n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹ < 1
  · by_cases h1 : Nat.clog 2 n + 1 ≤ 2 ^ 40 ∨ (Nat.log 2 lam) ^ 2 ≤ 2 ^ 40
    · exact hr1 w n lam hlam hn hnw hw1 h1
    · push Not at h1
      exact hcore w n lam hlam hn hnw hw h0 h1.1 h1.2
  · push Not at h0
    have hq : (0 : ℝ) ≤ 2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2) := by
      positivity
    exact regime0A w n _ _ _ _ _ _ _ hq (by positivity) hq h0
end CombXA.RegimesA
end
section
set_option autoImplicit false
namespace CombXA.R1A
open OblivRAM OblivHT OblivHT2 OblivHTXA OblivRAMLib CombX.Wrap CombX.Regimes CombXA.CkxLA
open OblivRAMLib2.ScanX OblivRAMLib2.ScanHT2 OblivRAMLib2.Lift
open scoped ENNReal
variable {w n K : ℕ}
theorem htSecureXA_mono {m₁ m₂ : ℕ} {M : Machine w K} {fuel : ℕ} {ε ε' : ℝ}
    (h : HTSecureXA n m₁ m₂ M fuel ε) (hε : ε ≤ ε') : HTSecureXA n m₁ m₂ M fuel ε' := by
  obtain ⟨Sim, κ, hκ, hS⟩ := h
  exact ⟨Sim, κ, hκ, fun I ab T hI hv => close_mono (hS I ab T hI hv) hε⟩
theorem outer_bind_le {α β γ : Type} (p : PMF α) (f : α → PMF β) (g : α → PMF γ) (S : Set β)
    (S' : Set γ)
    (h : ∀ a, (f a).toOuterMeasure S ≤ (g a).toOuterMeasure S') :
    (p.bind f).toOuterMeasure S ≤ (p.bind g).toOuterMeasure S' := by
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) zero_le
theorem buildTr_wrap {K' : ℕ} (hK : K ≤ K') (A D : ℕ) (hA : 3 * n ≤ A) (M : Machine w K)
    (fuel : ℕ) (tb : Trace) (δ : ℝ) (h : BuildTr n M fuel tb δ) :
    BuildTr n (wrapM hK A D M) fuel (shT A D tb) δ := by
  intro I hI
  refine le_trans (ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    (CombXA.TraceXA.outer_le_one _ _)) ?_) (h I hI)
  refine outer_bind_le _ _ _ _ _ fun O => outer_bind_le _ _ _ _ _ fun π => ?_
  rw [run_wrapM hK, rd_setIn, (rfl : rd hK (fun _ : Fin (K' + 3) => Word.zero w) = fun _ => Word.zero w),
    loadArr_comp_sh A D hA, PMF.toOuterMeasure_map_apply]
  refine (PMF.toOuterMeasure _).mono fun y hy hg => hy ?_
  obtain ⟨r, m, rfl⟩ := hg
  exact ⟨_, _, rfl⟩
theorem err_le5 (l n : ℕ) (hl : 1 ≤ l) (hn : l ^ 11 ≤ n) :
    5 * (4 * ((l + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (l + 1)) ≤
      (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ := by
  have hN : 20 * (l + 1).factorial * l ^ (10 * l) ≤ (32 * n) ^ (l + 1) := by
    have f1 : (l + 1).factorial ≤ (2 * l) ^ (l + 1) :=
      (Nat.factorial_le_pow (l + 1)).trans (Nat.pow_le_pow_left (by omega) _)
    have f2 : (32 * l ^ 11) ^ (l + 1) ≤ (32 * n) ^ (l + 1) :=
      Nat.pow_le_pow_left (by omega) _
    have f3 : 20 * (2 * l) ^ (l + 1) * l ^ (10 * l) ≤ (32 * l ^ 11) ^ (l + 1) := by
      rw [mul_pow, mul_pow, ← pow_mul]
      have e1 : 20 * (2 ^ (l + 1) * l ^ (l + 1)) * l ^ (10 * l) =
          (20 * 2 ^ (l + 1)) * l ^ (11 * l + 1) := by
        rw [show 11 * l + 1 = (l + 1) + 10 * l by ring, pow_add]; ring
      rw [e1]
      apply Nat.mul_le_mul
      · calc 20 * 2 ^ (l + 1) ≤ 32 * 2 ^ (l + 1) := by omega
          _ = 2 ^ (l + 6) := by ring
          _ ≤ 2 ^ (5 * (l + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 32 ^ (l + 1) := by rw [pow_mul]; norm_num
      · exact Nat.pow_le_pow_right (by omega) (by omega)
    calc 20 * (l + 1).factorial * l ^ (10 * l) ≤ 20 * (2 * l) ^ (l + 1) * l ^ (10 * l) := by
          apply Nat.mul_le_mul_right; exact Nat.mul_le_mul_left _ f1
      _ ≤ _ := f3.trans f2
  have hlR : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hnR : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn
    exact_mod_cast this
  have hpos : (0 : ℝ) < (32 * (n : ℝ)) ^ (l + 1) := by positivity
  have hP : (0 : ℝ) < (l : ℝ) ^ (10 * l) := by positivity
  have hR : (20 * ((l + 1).factorial : ℝ)) * (l : ℝ) ^ (10 * l) ≤ (32 * (n : ℝ)) ^ (l + 1) := by
    exact_mod_cast hN
  have e5 : 5 * (4 * ((l + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (l + 1)) =
      20 * ((l + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (l + 1) := by ring
  rw [e5]
  have hA : 20 * ((l + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (l + 1) ≤ ((l : ℝ) ^ (10 * l))⁻¹ := by
    rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ hP]; exact hR
  have hB : (l : ℝ) ^ ((l : ℝ) / 2) ≤ (l : ℝ) ^ (10 * l) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hlR
    push_cast; linarith [show (0 : ℝ) ≤ l by positivity]
  have hC : 0 < (l : ℝ) ^ ((l : ℝ) / 2) := Real.rpow_pos_of_pos (by linarith) _
  calc 20 * ((l + 1).factorial : ℝ) / (32 * (n : ℝ)) ^ (l + 1) ≤ ((l : ℝ) ^ (10 * l))⁻¹ := hA
    _ ≤ ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ := inv_anti₀ hC hB
    _ ≤ (n : ℝ) ^ 2 * ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ := by
      have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hnR
      have h0 : 0 ≤ ((l : ℝ) ^ ((l : ℝ) / 2))⁻¹ := inv_nonneg.mpr hC.le
      nlinarith
theorem regime1A : CombXA.RegimesA.R1StmtA := by
  intro w n lam hlam hn hnw hw1 h1
  set l := Nat.log 2 lam with hl
  have hl16 : 16 ≤ l := by
    rw [hl]; exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hlam
  have hl1 : 1 ≤ l := by omega
  have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow _ _ (by omega)) hn
  have h4n : 4 * (l + 1) ≤ n := by
    have : l ^ 2 ≤ l ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  obtain ⟨Mc, fuel, hMc⟩ := OptHT.cuckoo_ht_x_trace w n l hw1 hn1 hnw
  have hmin : min (4 * (l + 1)) n = 4 * (l + 1) := min_eq_left h4n
  refine ⟨fun τ => wrapM (show 960 ≤ 990 by norm_num) (3 * n + 3 * (4 * (l + 1)))
    (3 * (4 * (l + 1))) (Mc τ 0), fuel, fun τ hτ => ?_⟩
  have h2w : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw1
  obtain ⟨hq, hc, hs, tb, ht⟩ := hMc τ 0 hτ (by omega)
  rw [hmin] at hc hs
  refine ⟨?_, ?_, ?_⟩
  · intro r x nx hx
    obtain ⟨a1, a2, a3⟩ := queriesWithin_wrapM _ _ _ _ τ 0 2 hq r x nx hx
    exact ⟨a1, a2, by omega⟩
  · have hc' := costX_wrap (show 960 ≤ 990 by norm_num) hw1 (m₂ := 4 * (l + 1)) _ fuel _ _ _ _ hc
    refine htCostX_mono hc' ?_ (pow_le_pow_right₀ (by norm_num) (by norm_num)) ?_ ?_
    · exact cost_le n (Nat.clog 2 n) l hl1 h1
    · exact cost_le n (Nat.clog 2 n) l hl1 h1
    · have hl2n : l ^ 2 ≤ n := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hn
      have : 3 * (4 * (l + 1)) ≤ n := le_trans (twelve_le l hl16) hl2n
      have h40 : 2 ^ 1100 * n + n ≤ 2 ^ 1140 * n := big_le n
      generalize 2 ^ 1100 * n = X at *
      generalize 2 ^ 1140 * n = Y at *
      omega
  · have hsw := secureX_wrap (show 960 ≤ 990 by norm_num) hw1 (m₂ := 4 * (l + 1)) _ fuel _ hs
    have htw := buildTr_wrap (show 960 ≤ 990 by norm_num) (3 * n + 3 * (4 * (l + 1)))
      (3 * (4 * (l + 1))) (by omega) _ fuel tb _ ht
    have h5 := CombXA.TraceXA.secureXA_of_trace _ fuel _ _ _ hsw htw
    refine htSecureXA_mono h5 ?_
    have := err_le5 l n hl1 hn
    linarith
end CombXA.R1A
end
section
set_option autoImplicit false
namespace CombXA.MainA
open OblivRAM OblivHT OblivHT2 OblivHTXA
theorem comb_ht_xa (w n lam : ℕ) (hlam : 2 ^ 16 ≤ lam) (hn : (Nat.log 2 lam) ^ 11 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) :
    ∃ (M : ℕ → Machine w 990) (fuel : ℕ), ∀ τ : ℕ, τ < 2 ^ w →
      QueriesWithin (M τ) τ 0 (2 ^ w) ∧
      HTCostX n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
        (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1140)
        (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1140 * n) ∧
      HTSecureXA n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
        ((n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹) :=
  CombXA.RegimesA.comb_ht_xa_of_core CombXA.R2CoreA.coreA CombXA.R1A.regime1A w n lam hlam hn hnw hw
end CombXA.MainA
end

-- ===== solution =====
open OblivRAM OblivHT OblivHT2 OblivHTXA
theorem solution (w n lam : ℕ) (hlam : 2 ^ 16 ≤ lam) (hn : (Nat.log 2 lam) ^ 11 ≤ n)
    (hnw : 32 * n ≤ 2 ^ w) (hw : (10 * (Nat.log 2 (Nat.log 2 lam) + 1)) ^ 4 ≤ w) :
    ∃ (M : ℕ → Machine w 990) (fuel : ℕ), ∀ τ : ℕ, τ < 2 ^ w →
      QueriesWithin (M τ) τ 0 (2 ^ w) ∧
      HTCostX n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
        (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1140)
        (2 ^ 1140 * n * (1 + (Nat.clog 2 n : ℝ) / (Nat.log 2 lam : ℝ) ^ 2))
        (2 ^ 1140 * n) ∧
      HTSecureXA n (4 * (Nat.log 2 lam + 1)) (4 * (Nat.log 2 lam + 1)) (M τ) fuel
        ((n : ℝ) ^ 2 * ((Nat.log 2 lam : ℝ) ^ ((Nat.log 2 lam : ℝ) / 2))⁻¹) :=
  CombXA.MainA.comb_ht_xa w n lam hlam hn hnw hw
