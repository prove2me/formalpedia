-- Prove2me | Definitions.hex_7c.hex_f2.Def_OptORAMReb
-- name    : OptORAMReb
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-12T18:23:14.367565+00:00
-- url     : https://prove2.me/theorems/7cf27b3b-ceef-5ae5-b707-dea176efb702
-- title:
--   OptORAMa headline: objects of the rebuild-step statements
-- statement:
--   objects of the two rebuild-step statements: `HypA/HypCR/HypB/HypD/LevR/AHyp/RHyp`, `GoodR`, `MrgHyp`, `MrgM`, the extract/merge controller programs `dXc/xtN/p1020/preM`, `PhS`/`PFormD`.
-- source:
--   Asharov, Komargodski, Lin, Nayak, Peserico, Shi, OptORAMa: Optimal Oblivious RAM, eprint 2018/892, https://eprint.iacr.org/2018/892; intermediate object of the Lean proof of OptORAM.optorama_hard (Theorem 9.2)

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

-- Definitions for the OptORAMa headline split: the objects of the rebuild-step statements
-- (instance hypotheses `HypA`/`HypCR`/`HypB`/`HypD`/`LevR`, the merge coupling `MrgHyp`, the
-- post-access invariant `GoodR`, extract/merge circuit programs `dXc`/`xtN`/`p1020`, `MrgM`).
set_option autoImplicit false
set_option autoImplicit false
section
set_option autoImplicit false
namespace Headline.Dict
open OblivRAM
variable {w : ℕ} {σ : Type}
def aexec : List (LIns σ w) → σ → List (Word w) → σ × List (LReq w)
  | [], s, _ => (s, [])
  | .rd a u :: p, s, ans =>
    ((aexec p (u s (ans.headD (Word.zero w))) ans.tail).1,
      (false, a s, Word.zero w) :: (aexec p (u s (ans.headD (Word.zero w))) ans.tail).2)
  | .wr a v u :: p, s, ans =>
    ((aexec p (u s) ans.tail).1, (true, a s, v s) :: (aexec p (u s) ans.tail).2)
  | .up u :: p, s, ans => aexec p (u s) ans
end Headline.Dict
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K N : ℕ}
namespace Machine
theorem run_zero (M : Machine w K) (O : Oracle w) (r : Regs w K) (m : Mem w) :
    M.run O 0 r m = PMF.pure none := rfl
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
theorem rd_setIn (r' : Regs w K') (x : Fin 3 → Word w) : rd hK (setIn r' x) = setIn (rd hK r') x := by
  funext i; simp [rd, setIn]
theorem ext_lo (r' : Regs w K') (r : Regs w K) (i : Fin (K' + 3)) (hi : (i : ℕ) < 3) :
    ext r' r i = r ⟨i, by omega⟩ := by
  simp only [ext]; rw [dif_pos (by omega)]
end CombX.Wrap
end
section
set_option autoImplicit false
namespace Headline.Regmap
open OblivRAM OblivRAMLib OblivRAMLib.Machine Headline.Dict
variable {w : ℕ}
theorem dR_val (i : Fin 17) : (dR i : ℕ) = 963 + i := rfl
def DSOk (s : DS w) : Prop := s.key < 2 ^ w ∧ s.pos < 2 ^ w ∧ s.j < 2 ^ w
theorem ofNat_val_of_lt {a : ℕ} (h : a < 2 ^ w) : (Word.ofNat w a).val = a := by
  simp [Word.ofNat, Nat.mod_eq_of_lt h]
theorem decDS_encDS (s : DS w) (hs : DSOk s) (hw : 1 ≤ w) : decDS (encDS s) = s := by
  have h2 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  obtain ⟨k, p, j, fl, hx, hy, res, ne⟩ := s
  obtain ⟨hk, hp, hj⟩ := hs
  simp only at hk hp hj
  simp only [decDS, encDS]
  congr 1
  · simp [ofNat_val_of_lt hk]
  · simp [ofNat_val_of_lt hp]
  · simp [ofNat_val_of_lt hj]
  · cases fl <;> simp [Word.ofNat, Nat.mod_eq_of_lt h2]
  · funext c; fin_cases c <;> simp
  · funext c; fin_cases c <;> simp
  · rcases res with _ | e
    · simp [Word.ofNat]
    · have : (1 : ℕ) % 2 ^ w = 1 := Nat.mod_eq_of_lt h2
      simp only [Fin.isValue, Option.isSome_some, if_true, Word.ofNat, this]
      simp
      funext c; fin_cases c <;> simp
  · funext c; fin_cases c <;> simp
theorem setDS_out (r : Regs w 1021) (s : DS w) (i : Fin (1021 + 3)) (h : i.val < 963 ∨ 980 ≤ i.val) :
    setDS r s i = r i := by
  simp only [setDS]; rw [dif_neg (by omega)]
theorem rd_setDS (r : Regs w 1021) (s : DS w) : CombX.Wrap.rd hP (setDS r s) = CombX.Wrap.rd hP r := by
  funext i
  simp only [CombX.Wrap.rd]
  apply setDS_out
  left; have := i.isLt; show (i : ℕ) < 963; omega
theorem getDS_ext (r : Regs w 1021) (ri : Regs w 960) : getDS (CombX.Wrap.ext r ri) = getDS r := by
  simp only [getDS, CombX.Wrap.ext]
  congr 1
  funext i
  rw [dif_neg (by simp only [dR_val]; omega)]
end Headline.Regmap
end
section
set_option autoImplicit false
namespace Headline.PExec
open OblivRAM Headline.Dict
variable {w : ℕ} {σ : Type}
def mapU (f : σ → σ) : LIns σ w → LIns σ w
  | .rd a u => .rd a (fun s v => f (u s v))
  | .wr a v u => .wr a v (fun s => f (u s))
  | .up u => .up (fun s => f (u s))
section pexec
variable {K : ℕ} (M : Machine w K) (O : Oracle w) (fP NP : ℕ) (hNP : 0 < NP)
noncomputable def pexec : List (LIns σ w) → σ → Regs w K → Mem w →
    PMF (Option (Regs w K × Mem w × Hist w))
  | [], _, r, m => PMF.pure (some (r, m, []))
  | .up u :: q, s, r, m => pexec q (u s) r m
  | .rd a u :: q, s, r, m =>
    (M.run O fP (setIn r (toReq NP hNP (false, a s, Word.zero w)).encode) m).bind fun
      | none => PMF.pure none
      | some (r', m', t) => (pexec q (u s (r' 0)) r' m').map
          (Option.map fun x => (x.1, x.2.1, (r' 0, t) :: x.2.2))
  | .wr a v u :: q, s, r, m =>
    (M.run O fP (setIn r (toReq NP hNP (true, a s, v s)).encode) m).bind fun
      | none => PMF.pure none
      | some (r', m', t) => (pexec q (u s) r' m').map
          (Option.map fun x => (x.1, x.2.1, (r' 0, t) :: x.2.2))
end pexec
theorem allSt_head {I : σ → Prop} : ∀ (p : List (LIns σ w)) (s : σ), AllSt I I p s → I s := by
  intro p s h
  cases p with
  | nil => exact h
  | cons i p => cases i <;> exact h.1
def IPres (I : σ → Prop) : LIns σ w → Prop
  | .rd _ u => ∀ s v, I s → I (u s v)
  | .wr _ _ u => ∀ s, I s → I (u s)
  | .up u => ∀ s, I s → I (u s)
section mapU
variable {K : ℕ} (M : Machine w K) (O : Oracle w) (fP NP : ℕ) (hNP : 0 < NP)
theorem pexec_mapU (f : σ → σ) (I : σ → Prop) (hf : ∀ t, I t → f t = t) :
    ∀ (p : List (LIns σ w)) (s : σ) (r : Regs w K) (m : Mem w), AllSt I I p s →
      pexec M O fP NP hNP (p.map (mapU f)) s r m = pexec M O fP NP hNP p s r m := by
  intro p
  induction p with
  | nil => intros; rfl
  | cons i p ih =>
    intro s r m h
    cases i with
    | rd a u =>
      simp only [List.map_cons, mapU, pexec]
      congr 1; funext o
      rcases o with _ | ⟨r1, m1, t1⟩
      · rfl
      · dsimp only
        rw [hf _ (allSt_head p _ (h.2 _)), ih _ _ _ (h.2 _)]
    | wr a v u =>
      simp only [List.map_cons, mapU, pexec]
      congr 1; funext o
      rcases o with _ | ⟨r1, m1, t1⟩
      · rfl
      · dsimp only
        rw [hf _ (allSt_head p _ h.2), ih _ _ _ h.2]
    | up u =>
      simp only [List.map_cons, mapU, pexec]
      rw [hf _ (allSt_head p _ h.2), ih _ _ _ h.2]
end mapU
theorem nrm_of_bd {B : ℕ} (hB : B < 2 ^ w) (hw : 1 ≤ w) (s : DS w) (h : Bd B s) :
    Headline.Regmap.decDS (Headline.Regmap.encDS s) = s :=
  Headline.Regmap.decDS_encDS s ⟨h.1, by have := h.2.1; omega, by have := h.2.2; omega⟩ hw
end Headline.PExec
end
section
set_option autoImplicit false
namespace Headline.PProc
open OblivRAM Headline.Dict Headline.PExec
variable {w : ℕ} {σ : Type}
theorem cntQ_append (p q : List (PIns σ w)) : cntQ (p ++ q) = cntQ p + cntQ q := by
  induction p with
  | nil => simp [cntQ]
  | cons i p ih => cases i <;> simp only [List.cons_append, cntQ, ih] <;> omega
section run
variable {K : ℕ} (M : Machine w K) (O : Oracle w) (fP NP : ℕ) (hNP : 0 < NP)
noncomputable def qexec : List (PIns σ w) → σ → Regs w K → Mem w →
    PMF (Option (σ × Regs w K × Mem w × Hist w))
  | [], s, r, m => PMF.pure (some (s, r, m, []))
  | .up u :: p, s, r, m => qexec p (u s) r m
  | .acc q u :: p, s, r, m =>
    (M.run O fP (setIn r (toReq NP hNP (q s)).encode) m).bind fun
      | none => PMF.pure none
      | some (r', m', t) => (qexec p (u s (r' 0) t) r' m').map
          (Option.map fun x => (x.1, x.2.1, x.2.2.1, (r' 0, t) :: x.2.2.2))
noncomputable def qcont {N : ℕ} (A : Adversary w N) (T : ℕ) (h0 : Hist w) :
    Option (σ × Regs w K × Mem w × Hist w) → PMF (Option (Hist w))
  | none => PMF.pure none
  | some (_, r', m', hs) => realRun M fP O A T r' m' (h0 ++ hs)
theorem bind_congr_supp' {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).2 ha, zero_mul, zero_mul]
noncomputable def qk (q : List (PIns σ w)) :
    Option (σ × Regs w K × Mem w × Hist w) → PMF (Option (σ × Regs w K × Mem w × Hist w))
  | none => PMF.pure none
  | some (s', r', m', h) => (qexec M O fP NP hNP q s' r' m').map
      (Option.map fun x => (x.1, x.2.1, x.2.2.1, h ++ x.2.2.2))
theorem qexec_append (q : List (PIns σ w)) : ∀ (p : List (PIns σ w)) (s : σ) (r : Regs w K)
    (m : Mem w), qexec M O fP NP hNP (p ++ q) s r m =
      (qexec M O fP NP hNP p s r m).bind (qk M O fP NP hNP q) := by
  intro p
  induction p with
  | nil =>
    intro s r m
    simp only [List.nil_append, qexec, PMF.pure_bind, qk, List.nil_append]
    conv_lhs => rw [← PMF.map_id (qexec M O fP NP hNP q s r m)]
    congr 1; funext o; rcases o with _ | ⟨a, b, c, d⟩ <;> rfl
  | cons i p ih =>
    intro s r m
    cases i with
    | up u => exact ih (u s) r m
    | acc a u =>
      simp only [List.cons_append, qexec, PMF.bind_bind]
      congr 1; funext o
      rcases o with _ | ⟨r1, m1, t1⟩
      · simp [qk]
      · dsimp only
        rw [ih, PMF.map_bind, PMF.bind_map]
        congr 1; funext x
        rcases x with _ | ⟨s2, r2, m2, h2⟩
        · simp [qk, PMF.pure_map]
        · simp only [Function.comp, Option.map_some, qk, PMF.map_comp]
          congr 1; funext y; rcases y with _ | ⟨a, b, c, d⟩ <;> rfl
def R0 (r1 r2 : Regs w K) : Prop := ∀ i : Fin (K + 3), 3 ≤ i.val → r1 i = r2 i
theorem setIn_R0 {r1 r2 : Regs w K} (h : R0 r1 r2) (x : Fin 3 → Word w) : setIn r1 x = setIn r2 x := by
  funext i
  simp only [setIn]
  split_ifs with hi
  · rfl
  · exact h i (by omega)
end run
end Headline.PProc
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K : ℕ}
namespace Machine
def appendOut (t1 : Trace) : Option (Regs w K × Mem w × Trace) → Option (Regs w K × Mem w × Trace) :=
  Option.map fun x => (x.1, x.2.1, t1 ++ x.2.2)
end Machine
end OblivRAMLib
end
section
namespace OblivRAMLib
open OblivRAM
variable {w K : ℕ}
inductive DetExec (M : Machine w K) (O : Oracle w) :
    Regs w K → Mem w → Regs w K → Mem w → Trace → ℕ → Prop
  | refl (r : Regs w K) (m : Mem w) : DetExec M O r m r m [] 0
  | read {r : Regs w K} {m : Mem w} {a : ℕ} {nx : Word w → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .read a nx → DetExec M O (nx (m a)) m r' m' t k →
        DetExec M O r m r' m' ((false, a) :: t) (k + 1)
  | write {r : Regs w K} {m : Mem w} {a : ℕ} {v : Word w} {nx : Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .write a v nx → DetExec M O nx (Function.update m a v) r' m' t k →
        DetExec M O r m r' m' ((true, a) :: t) (k + 1)
  | skip {r : Regs w K} {m : Mem w} {hk : 0 < 1} {nx : Fin 1 → Regs w K} {r' : Regs w K}
      {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .sample 1 hk nx → DetExec M O (nx 0) m r' m' t k → DetExec M O r m r' m' t (k + 1)
  | query {r : Regs w K} {m : Mem w} {x : Fin 3 → Word w} {nx : Word w → Regs w K}
      {r' : Regs w K} {m' : Mem w} {t : Trace} {k : ℕ} :
      M.step r = .query x nx → DetExec M O (nx (O x)) m r' m' t k → DetExec M O r m r' m' t (k + 1)
namespace DetExec
variable {M : Machine w K} {O : Oracle w}
theorem cast {r m r' m' t k t' k'} (h : DetExec M O r m r' m' t k) (ht : t = t') (hk : k = k') :
    DetExec M O r m r' m' t' k' := ht ▸ hk ▸ h
theorem trans {r m r1 m1 t1 k1 r2 m2 t2 k2}
    (h1 : DetExec M O r m r1 m1 t1 k1) (h2 : DetExec M O r1 m1 r2 m2 t2 k2) :
    DetExec M O r m r2 m2 (t1 ++ t2) (k1 + k2) := by
  induction h1 with
  | refl => simpa using h2
  | read hs _ ih => exact (DetExec.read hs (ih h2)).cast (by simp) (by omega)
  | write hs _ ih => exact (DetExec.write hs (ih h2)).cast (by simp) (by omega)
  | skip hs _ ih => exact (DetExec.skip hs (ih h2)).cast (by simp) (by omega)
  | query hs _ ih => exact (DetExec.query hs (ih h2)).cast (by simp) (by omega)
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
def HiEq (r r' : Regs w 990) : Prop := ∀ i : Fin (990 + 3), 965 ≤ i.val → r i = r' i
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
theorem appendOut_appendOut {K : ℕ} (t1 t2 : Trace) :
    (Machine.appendOut (w := w) (K := K) t1) ∘ (Machine.appendOut t2) =
      Machine.appendOut (t1 ++ t2) := by
  funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
theorem appendOut_nil {K : ℕ} : Machine.appendOut (w := w) (K := K) [] = id := by
  funext y; rcases y with _ | ⟨a, b, c⟩ <;> simp [Machine.appendOut]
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
namespace CombX.SubLaw
open OblivRAM OblivRAMLib OblivRAMLib.Machine
open scoped ENNReal
variable {w K : ℕ}
theorem run_some_mono (M : Machine w K) (O : Oracle w) :
    ∀ (f e : ℕ) (r : Regs w K) (m : Mem w) (y : Regs w K × Mem w × Trace),
      M.run O f r m (some y) ≤ M.run O (f + e) r m (some y) := by
  intro f
  induction f with
  | zero => intro e r m y; simp [Machine.run]
  | succ f ih =>
    intro e r m y
    rw [show f + 1 + e = (f + e) + 1 by omega]
    cases hs : M.step r with
    | halt => rw [run_succ_halt M O f r m hs, run_succ_halt M O (f + e) r m hs]
    | read a nx =>
      rw [run_succ_read M O f r m hs, run_succ_read M O (f + e) r m hs, PMF.map_apply,
        PMF.map_apply]
      refine ENNReal.tsum_le_tsum fun o => ?_
      rcases o with _ | x
      · simp
      · split_ifs
        · exact ih e _ m x
        · exact le_rfl
    | write a v nx =>
      rw [run_succ_write M O f r m hs, run_succ_write M O (f + e) r m hs, PMF.map_apply,
        PMF.map_apply]
      refine ENNReal.tsum_le_tsum fun o => ?_
      rcases o with _ | x
      · simp
      · split_ifs
        · exact ih e _ _ x
        · exact le_rfl
    | sample k hk nx =>
      rw [run_succ_sample M O f r m hs, run_succ_sample M O (f + e) r m hs, PMF.bind_apply,
        PMF.bind_apply]
      exact ENNReal.tsum_le_tsum fun i => by gcongr; exact ih e _ m y
    | query x nx =>
      rw [run_succ_query M O f r m hs, run_succ_query M O (f + e) r m hs]
      exact ih e _ m y
theorem run_some_mono' (M : Machine w K) (O : Oracle w) (f f' : ℕ) (hf : f ≤ f') (r : Regs w K)
    (m : Mem w) (y : Regs w K × Mem w × Trace) :
    M.run O f r m (some y) ≤ M.run O f' r m (some y) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hf
  exact run_some_mono M O f e r m y
end CombX.SubLaw
end
section
set_option autoImplicit false
namespace CombX.CallGe
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.SubLaw
def LeS {X : Type*} (p q : PMF (Option X)) : Prop := ∀ y, p (some y) ≤ q (some y)
theorem leS_refl {X : Type*} (p : PMF (Option X)) : LeS p p := fun _ => le_rfl
theorem leS_trans {X : Type*} {p q s : PMF (Option X)} (h1 : LeS p q) (h2 : LeS q s) : LeS p s :=
  fun y => (h1 y).trans (h2 y)
theorem leS_none {X : Type*} (q : PMF (Option X)) : LeS (PMF.pure none) q := fun y => by
  rw [PMF.pure_apply, if_neg (by simp)]; exact zero_le
theorem leS_bind {α X : Type*} (μ : PMF α) (F G : α → PMF (Option X)) (h : ∀ a, LeS (F a) (G a)) :
    LeS (μ.bind F) (μ.bind G) := fun y => by
  rw [PMF.bind_apply, PMF.bind_apply]
  exact ENNReal.tsum_le_tsum fun a => by gcongr; exact h a y
theorem leS_map {X Y : Type*} (p q : PMF (Option X)) (h : LeS p q) (f : X → Y) :
    LeS (p.map (Option.map f)) (q.map (Option.map f)) := fun y => by
  rw [PMF.map_apply, PMF.map_apply]
  refine ENNReal.tsum_le_tsum fun o => ?_
  rcases o with _ | x
  · simp
  · split_ifs
    · exact h x
    · exact le_rfl
end CombX.CallGe
end
section
set_option autoImplicit false
namespace Headline.GCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap
variable {w : ℕ}
theorem gLo_val : (gLo : ℕ) = 1017 := rfl
theorem gHi_val : (gHi : ℕ) = 1018 := rfl
theorem gLo_ne_gHi : gLo ≠ gHi := by decide
theorem gcnt_setG (r : Regs w 1021) (x : ℕ) (hx : x < 2 ^ w * 2 ^ w) : gcnt (setG r x) = x := by
  unfold gcnt setG
  rw [Function.update_self, Function.update_of_ne gLo_ne_gHi, Function.update_self]
  simp only [Word.ofNat]
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have : x / 2 ^ w < 2 ^ w := (Nat.div_lt_iff_lt_mul hp).mpr hx
  rw [Nat.mod_eq_of_lt this]
  exact Nat.div_add_mod' x (2 ^ w)
theorem setG_gcnt (r : Regs w 1021) : setG r (gcnt r) = r := by
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  have hlo : (r gLo).val < 2 ^ w := (r gLo).isLt
  have hhi : (r gHi).val < 2 ^ w := (r gHi).isLt
  have e1 : gcnt r % 2 ^ w = (r gLo).val := by
    unfold gcnt; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlo]
  have e2 : gcnt r / 2 ^ w = (r gHi).val := by
    unfold gcnt; rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hlo, Nat.add_zero]
  funext i
  unfold setG
  by_cases h1 : i = gHi
  · subst h1; rw [Function.update_self]; apply Fin.ext; simp only [Word.ofNat]
    rw [e2, Nat.mod_eq_of_lt hhi]
  · rw [Function.update_of_ne h1]
    by_cases h2 : i = gLo
    · subst h2; rw [Function.update_self]; apply Fin.ext; simp only [Word.ofNat]; rw [e1]
    · rw [Function.update_of_ne h2]
section K
variable {K : ℕ}
def HiEqG (K : ℕ) (r r' : Regs w 1021) : Prop :=
  ∀ i : Fin (1021 + 3), K + 3 ≤ i.val → i ≠ gLo → i ≠ gHi → r i = r' i
theorem hiEqG_trans {r r' r'' : Regs w 1021} (h : HiEqG K r r') (h' : HiEqG K r' r'') :
    HiEqG K r r'' := fun i hi h1 h2 => (h i hi h1 h2).trans (h' i hi h1 h2)
variable (hK : K ≤ 1021)
theorem hiEqG_ext (r : Regs w 1021) (x : Regs w K) : HiEqG K (ext r x) r := by
  intro i hi _ _; simp only [ext]; rw [dif_neg (by omega)]
theorem hiEqG_setG (r : Regs w 1021) (x : ℕ) : HiEqG K (setG r x) r := by
  intro i _ h1 h2
  unfold setG
  rw [Function.update_of_ne h2, Function.update_of_ne h1]
theorem setG_ext_congr {r r' : Regs w 1021} (h : HiEqG K r r') (x : Regs w K) (y : ℕ) :
    setG (ext r x) y = setG (ext r' x) y := by
  funext i
  unfold setG
  by_cases h1 : i = gHi
  · subst h1; simp only [Function.update_self]
  · rw [Function.update_of_ne h1, Function.update_of_ne h1]
    by_cases h2 : i = gLo
    · subst h2; simp only [Function.update_self]
    · rw [Function.update_of_ne h2, Function.update_of_ne h2]
      simp only [ext]
      split_ifs with h3
      · rfl
      · exact h i (by omega) h2 h1
theorem ext_hi (r : Regs w 1021) (x : Regs w K) (i : Fin (1021 + 3)) (hi : K + 3 ≤ i.val) :
    ext r x i = r i := by
  simp only [ext]; rw [dif_neg (by omega)]
theorem gcnt_ext (hK' : K ≤ 990) (r : Regs w 1021) (x : Regs w K) : gcnt (ext r x) = gcnt r := by
  unfold gcnt
  rw [ext_hi r x gHi (by rw [gHi_val]; omega), ext_hi r x gLo (by rw [gLo_val]; omega)]
theorem rd_setG (hK' : K ≤ 990) (r : Regs w 1021) (y : ℕ) : rd hK (setG r y) = rd hK r := by
  funext i
  simp only [rd, setG]
  have hi := i.isLt
  rw [Function.update_of_ne, Function.update_of_ne]
  · intro e; have := congrArg Fin.val e; simp [gLo, cR] at this; omega
  · intro e; have := congrArg Fin.val e; simp [gHi, cR] at this; omega
noncomputable def gcontK (N : Machine w 1021) (O : Oracle w) (f2 : ℕ) (c : GCallS w K)
    (r : Regs w 1021) (mem : Mem w) :
    Option (Regs w K × Mem w × Trace) → PMF (Option (Regs w 1021 × Mem w × Trace))
  | none => PMF.pure none
  | some (ri, mi, ti) =>
    if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt r + ti.length ≤ c.C then
      (N.run O f2 (gpost c r ri ti.length) (merge c.base c.Sp mem mi)).map
        (Machine.appendOut (relT c.base ti))
    else PMF.pure none
theorem gcontK_pos (N : Machine w 1021) (O : Oracle w) (f2 : ℕ) (c : GCallS w K) (r : Regs w 1021)
    (mem : Mem w) (ri : Regs w K) (mi : Mem w) (ti : Trace)
    (hg : (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt r + ti.length ≤ c.C) :
    gcontK N O f2 c r mem (some (ri, mi, ti)) =
      (N.run O f2 (gpost c r ri ti.length) (merge c.base c.Sp mem mi)).map
        (Machine.appendOut (relT c.base ti)) := by
  simp only [gcontK]; rw [if_pos hg]
section run
variable (hK' : K ≤ 990) (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w K))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hK c r)
  (hdep : ∀ r r', HiEqG K r r' → sel r = sel r') (O : Oracle w)
theorem gcontK_cons (c : GCallS w K) (f2 : ℕ) (r r1 : Regs w 1021)
    (mem mem1 : Mem w) (b : Bool) (a : ℕ) (ha : a < c.Sp)
    (hc1 : gcnt r1 = gcnt r + 1) (hpost : ∀ ri k, gpost c r1 ri k = gpost c r ri (k + 1))
    (hmg : ∀ mi, merge c.base c.Sp mem1 mi = merge c.base c.Sp mem mi)
    (o : Option (Regs w K × Mem w × Trace)) :
    gcontK N O f2 c r mem (o.map fun x => (x.1, x.2.1, (b, a) :: x.2.2)) =
      (gcontK N O f2 c r1 mem1 o).map
        (Option.map fun x => (x.1, x.2.1, (b, c.base + a) :: x.2.2)) := by
  rcases o with _ | ⟨ri, mi, ti⟩
  · simp [gcontK, PMF.pure_map]
  · simp only [Option.map_some, gcontK, List.length_cons]
    have hiff : ((∀ e ∈ (b, a) :: ti, e.2 < c.Sp) ∧ gcnt r + (ti.length + 1) ≤ c.C) ↔
        ((∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt r1 + ti.length ≤ c.C) := by
      rw [hc1]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun e he => h1 e (List.mem_cons_of_mem _ he), by omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun e he => ?_, by omega⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ha
        · exact h1 e he
    by_cases hb : (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt r1 + ti.length ≤ c.C
    · rw [if_pos (hiff.mpr hb), if_pos hb, hpost, hmg, PMF.map_comp]
      congr 1; funext z; rcases z with _ | ⟨a', b', c'⟩ <;> simp [Machine.appendOut, relT]
    · rw [if_neg (fun h => hb (hiff.mp h)), if_neg hb, PMF.pure_map]; rfl
include hK' hsel hdep in
theorem run_gcall_ge (c : GCallS w K) (hC : c.C < 2 ^ w * 2 ^ w) (f2 : ℕ) :
    ∀ (f : ℕ) (r : Regs w 1021) (mem : Mem w), sel r = some c →
      LeS ((c.M.run O f (rd hK r) (view c.base c.Sp mem)).bind (gcontK N O f2 c r mem))
        (N.run O (f + 1 + f2) r mem) := by
  intro f
  induction f with
  | zero =>
    intro r mem _
    simp only [Machine.run, PMF.pure_bind, gcontK]
    exact leS_none _
  | succ f ih =>
    intro r mem hr
    have hst := hsel r c hr
    rw [show f + 1 + 1 + f2 = (f + 1 + f2) + 1 by omega]
    cases hs : c.M.step (rd hK r) with
    | halt =>
      have hop : gcallOp hK c r = .sample 1 Nat.one_pos (fun _ => c.ret r) := by
        simp only [gcallOp, hs]
      rw [run_succ_halt c.M O f _ _ hs, PMF.pure_bind, run_succ_skip _ O _ r mem (hst.trans hop)]
      simp only [gcontK, List.length_nil, Nat.add_zero, gpost, ext_rd, setG_gcnt, merge_view, relT,
        List.map_nil, appendOut_nil, PMF.map_id]
      split_ifs
      · exact fun y => run_some_mono' _ O f2 (f + 1 + f2) (by omega) _ _ y
      · exact leS_none _
    | read a nx =>
      rw [run_succ_read c.M O f _ _ hs, PMF.bind_map]
      by_cases hb : a < c.Sp ∧ gcnt r < c.C
      · have hop : gcallOp hK c r =
            .read (c.base + a) (fun v => setG (ext r (nx v)) (gcnt r + 1)) := by
          simp only [gcallOp, hs, if_pos hb]
        obtain ⟨r1, hr1⟩ : ∃ r1, r1 = setG (ext r (nx (mem (c.base + a)))) (gcnt r + 1) :=
          ⟨_, rfl⟩
        have hva : view c.base c.Sp mem a = mem (c.base + a) := by simp [view, hb.1]
        have hrd : rd hK r1 = nx (mem (c.base + a)) := by rw [hr1, rd_setG hK hK', rd_ext]
        have hhi : HiEqG K r1 r := by
          rw [hr1]; exact hiEqG_trans (hiEqG_setG _ _) (hiEqG_ext _ _)
        have hc1 : gcnt r1 = gcnt r + 1 := by rw [hr1]; exact gcnt_setG _ _ (by omega)
        have hpost : ∀ ri k, gpost c r1 ri k = gpost c r ri (k + 1) := by
          intro ri k; simp only [gpost]; rw [setG_ext_congr hhi, hc1]; congr 2; omega
        have hP1 : sel r1 = some c := (hdep _ _ hhi).trans hr
        rw [run_succ_read _ O _ r mem (hst.trans hop), ← hr1, hva]
        have e : (fun o => gcontK N O f2 c r mem
            (Option.map (fun x => (x.1, x.2.1, (false, a) :: x.2.2)) o)) =
            fun o => (gcontK N O f2 c r1 mem o).map
              (Option.map fun x => (x.1, x.2.1, (false, c.base + a) :: x.2.2)) :=
          funext fun o => gcontK_cons N O c f2 r r1 mem mem false a hb.1 hc1 hpost
            (fun _ => rfl) o
        rw [Function.comp_def, e, ← PMF.map_bind, ← hrd]
        exact leS_map _ _ (ih r1 mem hP1) _
      · have e : ∀ o, gcontK N O f2 c r mem
            (Option.map (fun x : Regs w K × Mem w × Trace => (x.1, x.2.1, (false, a) :: x.2.2)) o) =
              PMF.pure none := by
          intro o
          rcases o with _ | ⟨ri, mi, ti⟩
          · rfl
          · simp only [Option.map_some, gcontK, List.length_cons]
            rw [if_neg]
            rintro ⟨h1, h2⟩
            exact hb ⟨h1 (false, a) (by simp), by omega⟩
        simp only [Function.comp_def, e, PMF.bind_const]
        exact leS_none _
    | write a v nx =>
      rw [run_succ_write c.M O f _ _ hs, PMF.bind_map]
      by_cases hb : a < c.Sp ∧ gcnt r < c.C
      · have hop : gcallOp hK c r = .write (c.base + a) v (setG (ext r nx) (gcnt r + 1)) := by
          simp only [gcallOp, hs, if_pos hb]
        obtain ⟨r1, hr1⟩ : ∃ r1, r1 = setG (ext r nx) (gcnt r + 1) := ⟨_, rfl⟩
        have hrd : rd hK r1 = nx := by rw [hr1, rd_setG hK hK', rd_ext]
        have hhi : HiEqG K r1 r := by
          rw [hr1]; exact hiEqG_trans (hiEqG_setG _ _) (hiEqG_ext _ _)
        have hc1 : gcnt r1 = gcnt r + 1 := by rw [hr1]; exact gcnt_setG _ _ (by omega)
        have hpost : ∀ ri k, gpost c r1 ri k = gpost c r ri (k + 1) := by
          intro ri k; simp only [gpost]; rw [setG_ext_congr hhi, hc1]; congr 2; omega
        have hP1 : sel r1 = some c := (hdep _ _ hhi).trans hr
        obtain ⟨mem1, hm1⟩ : ∃ m1, m1 = Function.update mem (c.base + a) v := ⟨_, rfl⟩
        have hvw : view c.base c.Sp mem1 = Function.update (view c.base c.Sp mem) a v :=
          by rw [hm1]; exact view_update _ _ _ hb.1 _ _
        have hmg : ∀ mi, merge c.base c.Sp mem1 mi = merge c.base c.Sp mem mi :=
          fun mi => by rw [hm1]; exact merge_update _ _ _ hb.1 _ _ _
        rw [run_succ_write _ O _ r mem (hst.trans hop), ← hr1, ← hm1]
        have e : (fun o => gcontK N O f2 c r mem
            (Option.map (fun x => (x.1, x.2.1, (true, a) :: x.2.2)) o)) =
            fun o => (gcontK N O f2 c r1 mem1 o).map
              (Option.map fun x => (x.1, x.2.1, (true, c.base + a) :: x.2.2)) :=
          funext fun o => gcontK_cons N O c f2 r r1 mem mem1 true a hb.1 hc1 hpost hmg o
        rw [Function.comp_def, e, ← PMF.map_bind, ← hvw, ← hrd]
        exact leS_map _ _ (ih r1 mem1 hP1) _
      · have e : ∀ o, gcontK N O f2 c r mem
            (Option.map (fun x : Regs w K × Mem w × Trace => (x.1, x.2.1, (true, a) :: x.2.2)) o) =
              PMF.pure none := by
          intro o
          rcases o with _ | ⟨ri, mi, ti⟩
          · rfl
          · simp only [Option.map_some, gcontK, List.length_cons]
            rw [if_neg]
            rintro ⟨h1, h2⟩
            exact hb ⟨h1 (true, a) (by simp), by omega⟩
        simp only [Function.comp_def, e, PMF.bind_const]
        exact leS_none _
    | sample k hk nx =>
      have hop : gcallOp hK c r = .sample k hk (fun i => ext r (nx i)) := by
        simp only [gcallOp, hs]
      rw [run_succ_sample c.M O f _ _ hs, run_succ_sample _ O _ r mem (hst.trans hop),
        PMF.bind_bind]
      refine leS_bind _ _ _ fun i => ?_
      have hhi : HiEqG K (ext r (nx i)) r := hiEqG_ext _ _
      have hpost : ∀ ri k, gpost c (ext r (nx i)) ri k = gpost c r ri k := by
        intro ri k; simp only [gpost]; rw [setG_ext_congr hhi, gcnt_ext hK']
      have e : gcontK N O f2 c r mem = gcontK N O f2 c (ext r (nx i)) mem := by
        funext o; rcases o with _ | ⟨ri, mi, ti⟩
        · rfl
        · simp only [gcontK, hpost, gcnt_ext hK']
      have := ih (ext r (nx i)) mem ((hdep _ _ hhi).trans hr)
      rw [rd_ext] at this
      rw [e]; exact this
    | query x nx =>
      have hop : gcallOp hK c r = .query x (fun v => ext r (nx v)) := by simp only [gcallOp, hs]
      rw [run_succ_query c.M O f _ _ hs, run_succ_query _ O _ r mem (hst.trans hop)]
      have hhi : HiEqG K (ext r (nx (O x))) r := hiEqG_ext _ _
      have hpost : ∀ ri k, gpost c (ext r (nx (O x))) ri k = gpost c r ri k := by
        intro ri k; simp only [gpost]; rw [setG_ext_congr hhi, gcnt_ext hK']
      have e : gcontK N O f2 c r mem =
          gcontK N O f2 c (ext r (nx (O x))) mem := by
        funext o; rcases o with _ | ⟨ri, mi, ti⟩
        · rfl
        · simp only [gcontK, hpost, gcnt_ext hK']
      have := ih (ext r (nx (O x))) mem ((hdep _ _ hhi).trans hr)
      rw [rd_ext] at this
      rw [e]; exact this
end run
end K
end Headline.GCall
end
section
set_option autoImplicit false
namespace Headline.DOp
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict
variable {w : ℕ}
def Stab (r r' : Regs w 1021) : Prop :=
  ∀ i : Fin (1021 + 3), 980 ≤ i.val → i ≠ pcR → i ≠ mdR → i ≠ gLo → i ≠ gHi → r i = r' i
theorem stab_trans {r r' r'' : Regs w 1021} (h : Stab r r') (h' : Stab r' r'') : Stab r r'' :=
  fun i a b c d e => (h i a b c d e).trans (h' i a b c d e)
theorem stab_upd (r : Regs w 1021) (j : Fin (1021 + 3)) (v : Word w)
    (hj : j.val < 980 ∨ j = pcR ∨ j = mdR ∨ j = gLo ∨ j = gHi) : Stab (Function.update r j v) r := by
  intro i hi h1 h2 h3 h4
  rw [Function.update_of_ne]
  rintro rfl
  rcases hj with hj | rfl | rfl | rfl | rfl
  · omega
  · exact h1 rfl
  · exact h2 rfl
  · exact h3 rfl
  · exact h4 rfl
theorem stab_setPc (r : Regs w 1021) (k : ℕ) : Stab (setPc r k) r := stab_upd _ _ _ (by simp)
theorem stab_setMd (r : Regs w 1021) (k : ℕ) : Stab (setMd r k) r := stab_upd _ _ _ (by simp)
theorem stab_setG (r : Regs w 1021) (k : ℕ) : Stab (setG r k) r :=
  stab_trans (stab_upd _ _ _ (by simp)) (stab_upd _ _ _ (by simp))
theorem stab_setDS (r : Regs w 1021) (s : DS w) : Stab (setDS r s) r :=
  fun i hi _ _ _ _ => setDS_out r s i (Or.inr hi)
theorem stab_setIn (r : Regs w 1021) (x : Fin 3 → Word w) : Stab (setIn r x) r := by
  intro i hi _ _ _ _; simp only [setIn]; rw [dif_neg (by omega)]
theorem stab_ext (r : Regs w 1021) (x : Regs w 960) : Stab (ext r x) r :=
  fun i hi _ _ _ _ => ext_hi r x i (by omega)
theorem stab_of_hiEqG {r r' : Regs w 1021} (h : HiEqG 960 r r') : Stab r r' :=
  fun i hi _ _ h3 h4 => h i (by omega) h3 h4
theorem ofNat_val {k : ℕ} (hk : k < 2 ^ w) : (Word.ofNat w k).val = k := Nat.mod_eq_of_lt hk
theorem pc_setPc (r : Regs w 1021) {k : ℕ} (hk : k < 2 ^ w) : pcOf (setPc r k) = k := by
  simp [pcOf, setPc, ofNat_val hk]
theorem md_setMd (r : Regs w 1021) {k : ℕ} (hk : k < 2 ^ w) : mdOf (setMd r k) = k := by
  simp [mdOf, setMd, ofNat_val hk]
theorem pc_setMd (r : Regs w 1021) (k : ℕ) : pcOf (setMd r k) = pcOf r := by
  simp only [pcOf, setMd]; rw [Function.update_of_ne (by decide)]
theorem md_setPc (r : Regs w 1021) (k : ℕ) : mdOf (setPc r k) = mdOf r := by
  simp only [mdOf, setPc]; rw [Function.update_of_ne (by decide)]
theorem md_setDS (r : Regs w 1021) (s : DS w) : mdOf (setDS r s) = mdOf r := by
  simp only [mdOf]; rw [setDS_out]; right; decide
theorem pc_setIn (r : Regs w 1021) (x : Fin 3 → Word w) : pcOf (setIn r x) = pcOf r := by
  simp only [pcOf, setIn]; rw [dif_neg (by decide)]
theorem pc_setG (r : Regs w 1021) (k : ℕ) : pcOf (setG r k) = pcOf r := by
  simp only [pcOf, setG]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
theorem pc_ext (r : Regs w 1021) (x : Regs w 960) : pcOf (ext r x) = pcOf r := by
  simp only [pcOf]; rw [ext_hi r x pcR (by decide)]
theorem md_ext (r : Regs w 1021) (x : Regs w 960) : mdOf (ext r x) = mdOf r := by
  simp only [mdOf]; rw [ext_hi r x mdR (by decide)]
theorem getDS_upd (r : Regs w 1021) (j : Fin (1021 + 3)) (v : Word w) (hj : 980 ≤ j.val) :
    getDS (Function.update r j v) = getDS r := by
  simp only [getDS]
  congr 1; funext i
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; simp only [dR_val] at this; omega
theorem getDS_setPc (r : Regs w 1021) (k : ℕ) : getDS (setPc r k) = getDS r :=
  getDS_upd _ _ _ (by decide)
theorem getDS_setMd (r : Regs w 1021) (k : ℕ) : getDS (setMd r k) = getDS r :=
  getDS_upd _ _ _ (by decide)
theorem getDS_setG (r : Regs w 1021) (k : ℕ) : getDS (setG r k) = getDS r := by
  simp only [setG]; rw [getDS_upd _ _ _ (by decide), getDS_upd _ _ _ (by decide)]
theorem getDS_setIn (r : Regs w 1021) (x : Fin 3 → Word w) : getDS (setIn r x) = getDS r := by
  simp only [getDS]
  congr 1; funext i
  simp only [setIn]; rw [dif_neg (by simp only [dR_val]; omega)]
section comp
variable (N : Machine w 1021) (O : Oracle w) (f2 fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (p : List (LIns (DS w) w))
def dfuel : List (LIns (DS w) w) → ℕ
  | [] => f2
  | .up _ :: q => dfuel q + 1
  | _ :: q => dfuel q + (fP + 2)
noncomputable def dopW : List (LIns (DS w) w) → Regs w 1021 → Mem w →
    PMF (Option (Regs w 1021 × Mem w × Trace))
  | [], r, mem => N.run O f2 r mem
  | .up u :: q, r, mem => dopW q (setPc (setDS r (u (getDS r))) (pcOf r + 1)) mem
  | .rd a u :: q, r, mem =>
    (MP.run O fP (rd hP (setMd (setIn r (toReq NP hNP (reqOf (.rd a u) (getDS r))).encode) 1))
      (view base Sp mem)).bind fun
      | none => PMF.pure none
      | some (ri, mi, ti) =>
        if (∀ e ∈ ti, e.2 < Sp) ∧
            gcnt (setMd (setIn r (toReq NP hNP (reqOf (.rd a u) (getDS r))).encode) 1) + ti.length ≤ C
        then (dopW q (gpost (pCall MP base Sp C p)
            (setMd (setIn r (toReq NP hNP (reqOf (.rd a u) (getDS r))).encode) 1) ri ti.length)
            (merge base Sp mem mi)).map (Machine.appendOut (relT base ti))
        else PMF.pure none
  | .wr a v u :: q, r, mem =>
    (MP.run O fP (rd hP (setMd (setIn r (toReq NP hNP (reqOf (.wr a v u) (getDS r))).encode) 1))
      (view base Sp mem)).bind fun
      | none => PMF.pure none
      | some (ri, mi, ti) =>
        if (∀ e ∈ ti, e.2 < Sp) ∧
            gcnt (setMd (setIn r (toReq NP hNP (reqOf (.wr a v u) (getDS r))).encode) 1) +
              ti.length ≤ C
        then (dopW q (gpost (pCall MP base Sp C p)
            (setMd (setIn r (toReq NP hNP (reqOf (.wr a v u) (getDS r))).encode) 1) ri ti.length)
            (merge base Sp mem mi)).map (Machine.appendOut (relT base ti))
        else PMF.pure none
end comp
section run
variable (N : Machine w 1021) (O : Oracle w) (f2 fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (p : List (LIns (DS w) w)) (InD : Regs w 1021 → Prop)
  (hInD : ∀ r r', Stab r r' → InD r' → InD r)
  (hst : ∀ r, InD r → (pcOf r < p.length ∨ mdOf r = 1) → N.step r = dopOp MP base Sp C NP hNP p r)
  (hlen : p.length < 2 ^ w) (hC : C < 2 ^ w * 2 ^ w)
noncomputable def selD (r : Regs w 1021) : Option (GCallS w 960) := by
  classical
  exact if InD r ∧ mdOf r = 1 then some (pCall MP base Sp C p) else none
include hst in
theorem selD_spec : ∀ r c, selD MP base Sp C p InD r = some c →
    N.step r = gcallOp hP c r := by
  intro r c h
  simp only [selD] at h
  split_ifs at h with hc
  cases h
  rw [hst r hc.1 (Or.inr hc.2)]
  simp [dopOp, hc.2]
include hInD in
theorem selD_dep : ∀ r r', HiEqG 960 r r' → selD MP base Sp C p InD r = selD MP base Sp C p InD r' := by
  intro r r' h
  have h1 : InD r ↔ InD r' := ⟨hInD r' r (stab_of_hiEqG (fun i a b c => (h i a b c).symm)),
    hInD r r' (stab_of_hiEqG h)⟩
  have h2 : mdOf r = mdOf r' := by
    simp only [mdOf]; rw [h mdR (by decide) (by decide) (by decide)]
  simp only [selD]
  by_cases ha : InD r ∧ mdOf r = 1
  · rw [if_pos ha, if_pos ⟨h1.mp ha.1, by rw [← h2]; exact ha.2⟩]
  · rw [if_neg ha, if_neg (fun hb => ha ⟨h1.mpr hb.1, by rw [h2]; exact hb.2⟩)]
theorem gpost_props (r : Regs w 1021) (r1 : Regs w 1021) (hr1 : Stab r1 r) (hpc1 : pcOf r1 = pcOf r)
    (hpk : pcOf r + 1 < 2 ^ w) (ri : Regs w 960) (k : ℕ) :
    Stab (gpost (pCall MP base Sp C p) r1 ri k) r ∧
      pcOf (gpost (pCall MP base Sp C p) r1 ri k) = pcOf r + 1 ∧
      mdOf (gpost (pCall MP base Sp C p) r1 ri k) = 0 := by
  simp only [gpost, pCall, pRet]
  refine ⟨?_, ?_, ?_⟩
  · exact stab_trans (stab_setMd _ _) (stab_trans (stab_setPc _ _) (stab_trans (stab_setDS _ _)
      (stab_trans (stab_setG _ _) (stab_trans (stab_ext _ _) hr1))))
  · rw [pc_setMd, pc_setPc _ (by rw [pc_setG, pc_ext, hpc1]; exact hpk), pc_setG, pc_ext, hpc1]
  · rw [md_setMd _ (Nat.two_pow_pos w)]
include hInD hst hlen hC in
theorem dop_ge : ∀ (q : List (LIns (DS w) w)) (r : Regs w 1021) (mem : Mem w), InD r →
    mdOf r = 0 → p.drop (pcOf r) = q →
    LeS (dopW N O f2 fP MP base Sp C NP hNP p q r mem) (N.run O (dfuel f2 fP q) r mem) := by
  intro q
  induction q with
  | nil => intro r mem _ _ _; exact leS_refl _
  | cons i q ih =>
    intro r mem hD hm hq
    have hk : pcOf r < p.length := by
      by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at hq; cases hq
    have hpi : p[pcOf r]? = some i := by
      rw [← List.head?_drop, hq]; rfl
    have hq' : p.drop (pcOf r + 1) = q := by
      rw [← List.drop_drop, hq]; rfl
    have hpk : pcOf r + 1 < 2 ^ w := by omega
    have hs := hst r hD (Or.inl hk)
    cases i with
    | up u =>
      have hop : N.step r = .sample 1 Nat.one_pos
          (fun _ => setPc (setDS r (u (getDS r))) (pcOf r + 1)) := by
        rw [hs]; simp [dopOp, hm, hpi]
      simp only [dopW, dfuel]
      rw [run_succ_skip N O _ r mem hop]
      refine ih _ mem (hInD _ _ (stab_trans (stab_setPc _ _) (stab_setDS _ _)) hD) ?_ ?_
      · rw [md_setPc, md_setDS, hm]
      · rw [pc_setPc _ hpk, hq']
    | rd a u =>
      set r1 := setMd (setIn r (toReq NP hNP (reqOf (.rd a u) (getDS r))).encode) 1 with hr1
      have hop : N.step r = .sample 1 Nat.one_pos (fun _ => r1) := by
        rw [hs]; simp [dopOp, hm, hpi, hr1]
      have hstab1 : Stab r1 r := stab_trans (stab_setMd _ _) (stab_setIn _ _)
      have hsel : selD MP base Sp C p InD r1 = some (pCall MP base Sp C p) := by
        simp only [selD]
        rw [if_pos ⟨hInD _ _ hstab1 hD, by rw [hr1, md_setMd _ (Nat.one_lt_two_pow
          (by rintro rfl; simp at hlen; omega))]⟩]
      have hpc1 : pcOf r1 = pcOf r := by rw [hr1, pc_setMd, pc_setIn]
      simp only [dfuel]
      rw [show dfuel f2 fP q + (fP + 2) = (fP + 1 + dfuel f2 fP q) + 1 by omega,
        run_succ_skip N O _ r mem hop]
      refine leS_trans ?_ (run_gcall_ge hP (by norm_num) N (selD MP base Sp C p InD)
        (selD_spec N MP base Sp C NP hNP p InD hst)
        (selD_dep MP base Sp C p InD hInD) O (pCall MP base Sp C p) hC (dfuel f2 fP q) fP r1 mem hsel)
      simp only [dopW, ← hr1]
      refine leS_bind _ _ _ fun o => ?_
      rcases o with _ | ⟨ri, mi, ti⟩
      · exact leS_refl _
      · obtain ⟨g1, g2, g3⟩ := gpost_props MP base Sp C p r r1 hstab1 hpc1 hpk ri ti.length
        by_cases hg : (∀ e ∈ ti, e.2 < Sp) ∧ gcnt r1 + ti.length ≤ C
        · dsimp only
          rw [if_pos hg, gcontK_pos N O _ (pCall MP base Sp C p) r1 mem ri mi ti hg]
          exact leS_map _ _ (ih _ _ (hInD _ _ g1 hD) g3 (by rw [g2, hq'])) _
        · dsimp only
          rw [if_neg hg]
          exact leS_none _
    | wr a v u =>
      set r1 := setMd (setIn r (toReq NP hNP (reqOf (.wr a v u) (getDS r))).encode) 1 with hr1
      have hop : N.step r = .sample 1 Nat.one_pos (fun _ => r1) := by
        rw [hs]; simp [dopOp, hm, hpi, hr1]
      have hstab1 : Stab r1 r := stab_trans (stab_setMd _ _) (stab_setIn _ _)
      have hsel : selD MP base Sp C p InD r1 = some (pCall MP base Sp C p) := by
        simp only [selD]
        rw [if_pos ⟨hInD _ _ hstab1 hD, by rw [hr1, md_setMd _ (Nat.one_lt_two_pow
          (by rintro rfl; simp at hlen; omega))]⟩]
      have hpc1 : pcOf r1 = pcOf r := by rw [hr1, pc_setMd, pc_setIn]
      simp only [dfuel]
      rw [show dfuel f2 fP q + (fP + 2) = (fP + 1 + dfuel f2 fP q) + 1 by omega,
        run_succ_skip N O _ r mem hop]
      refine leS_trans ?_ (run_gcall_ge hP (by norm_num) N (selD MP base Sp C p InD)
        (selD_spec N MP base Sp C NP hNP p InD hst)
        (selD_dep MP base Sp C p InD hInD) O (pCall MP base Sp C p) hC (dfuel f2 fP q) fP r1 mem hsel)
      simp only [dopW, ← hr1]
      refine leS_bind _ _ _ fun o => ?_
      rcases o with _ | ⟨ri, mi, ti⟩
      · exact leS_refl _
      · obtain ⟨g1, g2, g3⟩ := gpost_props MP base Sp C p r r1 hstab1 hpc1 hpk ri ti.length
        by_cases hg : (∀ e ∈ ti, e.2 < Sp) ∧ gcnt r1 + ti.length ≤ C
        · dsimp only
          rw [if_pos hg, gcontK_pos N O _ (pCall MP base Sp C p) r1 mem ri mi ti hg]
          exact leS_map _ _ (ih _ _ (hInD _ _ g1 hD) g3 (by rw [g2, hq'])) _
        · dsimp only
          rw [if_neg hg]
          exact leS_none _
end run
theorem rd_setMd (r : Regs w 1021) (k : ℕ) : rd hP (setMd r k) = rd hP r := by
  funext i
  simp only [rd, setMd]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; have := i.isLt; simp [mdR, cR] at *; omega
theorem rd_setPc (r : Regs w 1021) (k : ℕ) : rd hP (setPc r k) = rd hP r := by
  funext i
  simp only [rd, setPc]
  rw [Function.update_of_ne]
  intro e; have := congrArg Fin.val e; have := i.isLt; simp [pcR, cR] at *; omega
theorem rd_call (r : Regs w 1021) (x : Fin 3 → Word w) :
    rd hP (setMd (setIn r x) 1) = setIn (rd hP r) x := by
  rw [rd_setMd, rd_setIn]
theorem getDS_setDS' (r : Regs w 1021) (s : DS w) : getDS (setDS r s) = decDS (encDS s) := by
  have : (fun i : Fin 17 => setDS r s (dR i)) = encDS s := by
    funext i
    have hi := i.isLt
    have h1 : 963 ≤ (dR i).val ∧ (dR i).val < 980 :=
      ⟨Nat.le_add_right 963 i, by show 963 + i.val < 980; omega⟩
    have h3 : (⟨(dR i).val - 963, by omega⟩ : Fin 17) = i :=
      Fin.ext (by show 963 + i.val - 963 = i.val; omega)
    show setDS r s (dR i) = encDS s i
    unfold setDS
    rw [dif_pos h1]
    exact congrArg (encDS s) h3
  rw [getDS, this]
end Headline.DOp
end
section
set_option autoImplicit false
namespace Headline.DOpP
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec
variable {w : ℕ}
def nrm (s : DS w) : DS w := decDS (encDS s)
theorem nrm_eq_of_bd {B : ℕ} (hB : B < 2 ^ w) (hw : 1 ≤ w) (s : DS w) (h : Bd B s) : nrm s = s :=
  nrm_of_bd hB hw s h
theorem reg_eq (r : Regs w 1021) (x : Fin 3 → Word w) (ri : Regs w 960) (g k : ℕ) (s : DS w) :
    setMd (setPc (setDS (setG (ext (setMd (setIn r x) 1) ri) g) s) k) 0 =
      ext (dstepR r s g k) ri := by
  funext i
  simp only [dstepR, setMd, setPc, setDS, setG, ext, setIn, Function.update_apply, Fin.ext_iff,
    mdR, pcR, gLo, gHi, cR]
  split_ifs <;> omega
theorem dstepR_ext (r : Regs w 1021) (ri : Regs w 960) (g k : ℕ) (s : DS w) :
    dstepR (ext r ri) s g k = ext (dstepR r s g k) ri := by
  funext i
  simp only [dstepR, setMd, setPc, setDS, setG, ext, Function.update_apply, Fin.ext_iff,
    mdR, pcR, gLo, gHi, cR]
  split_ifs <;> omega
theorem upd_ext (r : Regs w 1021) (ri : Regs w 960) (k : ℕ) (s : DS w) :
    setPc (setDS (ext r ri) s) k = ext (setPc (setDS r s) k) ri := by
  funext i
  simp only [setPc, setDS, ext, Function.update_apply, Fin.ext_iff, pcR, cR]
  split_ifs <;> omega
theorem gcnt_upd (r : Regs w 1021) (j : Fin (1021 + 3)) (v : Word w) (h1 : j ≠ gLo) (h2 : j ≠ gHi) :
    gcnt (Function.update r j v) = gcnt r := by
  simp only [gcnt]; rw [Function.update_of_ne h2.symm, Function.update_of_ne h1.symm]
theorem gcnt_setMd (r : Regs w 1021) (b : ℕ) : gcnt (setMd r b) = gcnt r :=
  gcnt_upd _ _ _ (by decide) (by decide)
theorem gcnt_setPc (r : Regs w 1021) (b : ℕ) : gcnt (setPc r b) = gcnt r :=
  gcnt_upd _ _ _ (by decide) (by decide)
theorem gcnt_setDS (r : Regs w 1021) (s : DS w) : gcnt (setDS r s) = gcnt r := by
  simp only [gcnt]; rw [setDS_out _ _ _ (by right; decide), setDS_out _ _ _ (by right; decide)]
theorem gcnt_setIn (r : Regs w 1021) (x : Fin 3 → Word w) : gcnt (setIn r x) = gcnt r := by
  simp only [gcnt, setIn]; rw [dif_neg (by decide), dif_neg (by decide)]
theorem gcnt_dstepR (r : Regs w 1021) (s : DS w) (g k : ℕ) (hg : g < 2 ^ w * 2 ^ w) :
    gcnt (dstepR r s g k) = g := by
  simp only [dstepR]; rw [gcnt_setMd, gcnt_setPc, gcnt_setDS, gcnt_setG _ _ hg]
theorem pc_dstepR (r : Regs w 1021) (s : DS w) (g k : ℕ) (hk : k < 2 ^ w) :
    pcOf (dstepR r s g k) = k := by
  simp only [dstepR]; rw [pc_setMd, pc_setPc _ hk]
theorem getDS_dstepR (r : Regs w 1021) (s : DS w) (g k : ℕ) :
    getDS (dstepR r s g k) = nrm s := by
  simp only [dstepR]; rw [getDS_setMd, getDS_setPc, getDS_setDS']; rfl
theorem gpost_eq (MP : Machine w 960) (base Sp C : ℕ) (p : List (LIns (DS w) w))
    (r : Regs w 1021) (x : Fin 3 → Word w) (ri : Regs w 960) (k : ℕ) (i : LIns (DS w) w)
    (hi : p.getD (pcOf r) (.up id) = i) :
    gpost (pCall MP base Sp C p) (setMd (setIn r x) 1) ri k =
      ext (dstepR r (retU i (getDS r) (ri 0)) (gcnt r + k) (pcOf r + 1)) ri := by
  have hpc : pcOf (setG (ext (setMd (setIn r x) 1) ri) (gcnt (setMd (setIn r x) 1) + k)) = pcOf r := by
    rw [pc_setG, pc_ext, pc_setMd, pc_setIn]
  have hds : getDS (setG (ext (setMd (setIn r x) 1) ri) (gcnt (setMd (setIn r x) 1) + k)) =
      getDS r := by
    rw [getDS_setG, getDS_ext, getDS_setMd, getDS_setIn]
  have h0 : setG (ext (setMd (setIn r x) 1) ri) (gcnt (setMd (setIn r x) 1) + k) 0 = ri 0 := by
    simp only [setG]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    exact ext_lo _ ri 0 (by norm_num)
  simp only [gpost, pCall, pRet]
  rw [hpc, hds, h0, hi, gcnt_setMd, gcnt_setIn, reg_eq]
theorem dctl_ext : ∀ (q : List (LIns (DS w) w)) (r : Regs w 1021) (hs : Hist w) (ri : Regs w 960),
    dctl q (ext r ri) hs = ext (dctl q r hs) ri := by
  intro q
  induction q with
  | nil => intros; rfl
  | cons i q ih =>
    intro r hs ri
    cases i with
    | up u => simp only [dctl]; rw [getDS_ext, pc_ext, upd_ext, ih]
    | rd a u => simp only [dctl]; rw [getDS_ext, pc_ext, gcnt_ext (by norm_num), dstepR_ext, ih]
    | wr a v u => simp only [dctl]; rw [getDS_ext, pc_ext, gcnt_ext (by norm_num), dstepR_ext, ih]
theorem bind_congr_supp {α β : Type*} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    rw [ha, zero_mul, zero_mul]
section main
variable (N : Machine w 1021) (O : Oracle w) (f2 fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (p : List (LIns (DS w) w))
noncomputable def dk (q : List (LIns (DS w) w)) (r : Regs w 1021) (mem : Mem w) :
    Option (Regs w 960 × Mem w × Hist w) → PMF (Option (Regs w 1021 × Mem w × Trace))
  | none => PMF.pure none
  | some (rP, mP, hs) =>
    if gok Sp C (gcnt r) hs = true then
      (N.run O f2 (ext (dctl q r hs) rP) (merge base Sp mem mP)).map
        (Machine.appendOut (relT base (trs hs)))
    else PMF.pure none
theorem merge_merge (b Sp : ℕ) (mem m1 m2 : Mem w) : merge b Sp (merge b Sp mem m1) m2 = merge b Sp mem m2 := by
  funext x; simp only [merge]; split_ifs <;> rfl
theorem dk_cons (q : List (LIns (DS w) w)) (r r' : Regs w 1021) (mem : Mem w) (ri : Regs w 960)
    (mi : Mem w) (ti : Trace) (hti : ∀ e ∈ ti, e.2 < Sp) (hgc : gcnt r + ti.length ≤ C)
    (R : Regs w 1021)
    (hdc : ∀ (hs : Hist w) (rP : Regs w 960), ext (dctl q r' hs) rP = ext (dctl q R hs) rP)
    (hg' : gcnt r' = gcnt r + ti.length) (i : LIns (DS w) w)
    (hdi : ∀ hs, dctl (i :: q) r ((ri 0, ti) :: hs) = dctl q R hs) :
    (fun o => (dk N O f2 base Sp C q r' (merge base Sp mem mi) o).map
        (Machine.appendOut (relT base ti))) =
      fun o => dk N O f2 base Sp C (i :: q) r mem
        (Option.map (fun x => (x.1, x.2.1, (ri 0, ti) :: x.2.2)) o) := by
  funext o
  rcases o with _ | ⟨rP, mP, hs⟩
  · simp [dk, Machine.appendOut, PMF.pure_map]
  · simp only [Option.map_some, dk, gok, hg', decide_eq_true hti, decide_eq_true hgc,
      Bool.true_and, hdi, merge_merge]
    split_ifs
    · rw [PMF.map_comp, appendOut_appendOut, hdc]
      congr 2
      simp [trs, relT]
    · simp [Machine.appendOut, PMF.pure_map]
theorem dopW_pexec (hlen : p.length < 2 ^ w) (hC : C < 2 ^ w * 2 ^ w) :
    ∀ (q : List (LIns (DS w) w)) (r : Regs w 1021) (mem : Mem w), p.drop (pcOf r) = q →
      dopW N O f2 fP MP base Sp C NP hNP p q r mem =
        (pexec MP O fP NP hNP (q.map (mapU nrm)) (getDS r) (rd hP r) (view base Sp mem)).bind
          (dk N O f2 base Sp C q r mem) := by
  intro q
  induction q with
  | nil =>
    intro r mem _
    simp only [dopW, List.map_nil, pexec, PMF.pure_bind, dk, gok, if_true, dctl, ext_rd,
      merge_view, trs, List.map_nil, List.flatten_nil, relT, appendOut_nil, PMF.map_id]
  | cons i q ih =>
    intro r mem hq
    have hk : pcOf r < p.length := by
      by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at hq; cases hq
    have hpi : p.getD (pcOf r) (.up id) = i := by
      rw [List.getD_eq_getElem?_getD, ← List.head?_drop, hq]; rfl
    have hq' : p.drop (pcOf r + 1) = q := by
      rw [← List.drop_drop, hq]; rfl
    have hpk : pcOf r + 1 < 2 ^ w := by omega
    cases i with
    | up u =>
      simp only [dopW, List.map_cons, mapU, pexec]
      rw [ih _ mem (by rw [pc_setPc _ hpk]; exact hq'), getDS_setPc, getDS_setDS', rd_setPc,
        rd_setDS]
      congr 1
    | rd a u =>
      simp only [dopW, List.map_cons, mapU, pexec, PMF.bind_bind, rd_call]
      refine bind_congr_supp _ _ _ fun o ho => ?_
      rcases o with _ | ⟨ri, mi, ti⟩
      · simp [dk]
      · dsimp only
        rw [PMF.bind_map]
        split_ifs with hg
        · rw [gcnt_setMd, gcnt_setIn] at hg
          rw [gpost_eq MP base Sp C p r _ ri ti.length _ hpi]
          set R := dstepR r (retU (.rd a u) (getDS r) (ri 0)) (gcnt r + ti.length) (pcOf r + 1)
            with hR
          have hgR : gcnt R + 0 = gcnt r + ti.length := by
            rw [hR, gcnt_dstepR _ _ _ _ (by omega)]; rfl
          rw [ih _ _ (by rw [pc_ext, hR, pc_dstepR _ _ _ _ hpk]; exact hq'), getDS_ext, rd_ext,
            hR, getDS_dstepR, ← hR,
            view_merge_run MP O fP base Sp mem _ ri mi ti ho hg.1, PMF.map_bind]
          congr 1
          refine dk_cons N O f2 base Sp C q r (ext R ri) mem ri mi ti hg.1 hg.2 R
            (fun hs rP => by rw [dctl_ext, ext_ext]) ?_ (.rd a u) (fun hs => ?_)
          · rw [gcnt_ext (by norm_num), ← hgR]; rfl
          · simp only [dctl, List.headD_cons, List.tail_cons, hR]; rfl
        · have e : (fun o => dk N O f2 base Sp C (.rd a u :: q) r mem
              (Option.map (fun (x : Regs w 960 × Mem w × Hist w) => (x.1, x.2.1, (ri 0, ti) :: x.2.2)) o)) =
              fun _ => PMF.pure none := by
            funext o
            rcases o with _ | ⟨rP, mP, hs⟩
            · rfl
            · rw [gcnt_setMd, gcnt_setIn] at hg
              simp only [Option.map_some, dk]
              split_ifs with hc
              · exfalso
                simp only [gok, Bool.and_eq_true, decide_eq_true_eq] at hc
                exact hg ⟨hc.1.1, hc.1.2⟩
              · rfl
          rw [Function.comp_def, e, PMF.bind_const]
    | wr a v u =>
      simp only [dopW, List.map_cons, mapU, pexec, PMF.bind_bind, rd_call]
      refine bind_congr_supp _ _ _ fun o ho => ?_
      rcases o with _ | ⟨ri, mi, ti⟩
      · simp [dk]
      · dsimp only
        rw [PMF.bind_map]
        split_ifs with hg
        · rw [gcnt_setMd, gcnt_setIn] at hg
          rw [gpost_eq MP base Sp C p r _ ri ti.length _ hpi]
          set R := dstepR r (retU (.wr a v u) (getDS r) (ri 0)) (gcnt r + ti.length) (pcOf r + 1)
            with hR
          have hgR : gcnt R + 0 = gcnt r + ti.length := by
            rw [hR, gcnt_dstepR _ _ _ _ (by omega)]; rfl
          rw [ih _ _ (by rw [pc_ext, hR, pc_dstepR _ _ _ _ hpk]; exact hq'), getDS_ext, rd_ext,
            hR, getDS_dstepR, ← hR,
            view_merge_run MP O fP base Sp mem _ ri mi ti ho hg.1, PMF.map_bind]
          congr 1
          refine dk_cons N O f2 base Sp C q r (ext R ri) mem ri mi ti hg.1 hg.2 R
            (fun hs rP => by rw [dctl_ext, ext_ext]) ?_ (.wr a v u) (fun hs => ?_)
          · rw [gcnt_ext (by norm_num), ← hgR]; rfl
          · simp only [dctl, List.headD_cons, List.tail_cons, hR]; rfl
        · have e : (fun o => dk N O f2 base Sp C (.wr a v u :: q) r mem
              (Option.map (fun (x : Regs w 960 × Mem w × Hist w) => (x.1, x.2.1, (ri 0, ti) :: x.2.2)) o)) =
              fun _ => PMF.pure none := by
            funext o
            rcases o with _ | ⟨rP, mP, hs⟩
            · rfl
            · rw [gcnt_setMd, gcnt_setIn] at hg
              simp only [Option.map_some, dk]
              split_ifs with hc
              · exfalso
                simp only [gok, Bool.and_eq_true, decide_eq_true_eq] at hc
                exact hg ⟨hc.1.1, hc.1.2⟩
              · rfl
          rw [Function.comp_def, e, PMF.bind_const]
theorem bd_getDS (r : Regs w 1021) : Bd (2 ^ w - 1) (getDS r) := by
  refine ⟨(r (dR 0)).isLt, ?_, ?_⟩
  · have := (r (dR 1)).isLt; show (r (dR 1)).val ≤ 2 ^ w - 1; omega
  · have := (r (dR 2)).isLt; show (r (dR 2)).val ≤ 2 ^ w - 1; omega
theorem dopW_pexec_bd (hw : 1 ≤ w) (hlen : p.length < 2 ^ w) (hC : C < 2 ^ w * 2 ^ w)
    (q : List (LIns (DS w) w)) (r : Regs w 1021) (mem : Mem w) (hq : p.drop (pcOf r) = q)
    (hI : AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) q (getDS r)) :
    dopW N O f2 fP MP base Sp C NP hNP p q r mem =
      (pexec MP O fP NP hNP q (getDS r) (rd hP r) (view base Sp mem)).bind
        (dk N O f2 base Sp C q r mem) := by
  rw [dopW_pexec N O f2 fP MP base Sp C NP hNP p hlen hC q r mem hq,
    pexec_mapU MP O fP NP hNP nrm (Bd (2 ^ w - 1))
      (fun t ht => nrm_eq_of_bd (Nat.sub_lt (Nat.two_pow_pos w) Nat.one_pos) hw t ht) q _ _ _ hI]
theorem dop_ge_pexec (InD : Regs w 1021 → Prop) (hInD : ∀ r r', Stab r r' → InD r' → InD r)
    (hst : ∀ r, InD r → (pcOf r < p.length ∨ mdOf r = 1) → N.step r = dopOp MP base Sp C NP hNP p r)
    (hw : 1 ≤ w) (hlen : p.length < 2 ^ w) (hC : C < 2 ^ w * 2 ^ w)
    (q : List (LIns (DS w) w)) (r : Regs w 1021) (mem : Mem w) (hD : InD r) (hm : mdOf r = 0)
    (hq : p.drop (pcOf r) = q) (hI : AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) q (getDS r)) :
    LeS ((pexec MP O fP NP hNP q (getDS r) (rd hP r) (view base Sp mem)).bind
        (dk N O f2 base Sp C q r mem))
      (N.run O (dfuel f2 fP q) r mem) := by
  rw [← dopW_pexec_bd N O f2 fP MP base Sp C NP hNP p hw hlen hC q r mem hq hI]
  exact dop_ge N O f2 fP MP base Sp C NP hNP p InD hInD hst hlen hC q r mem hD hm hq
end main
end Headline.DOpP
end
section
set_option autoImplicit false
namespace Headline.CCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall
variable {w : ℕ}
theorem wI_val {i : ℕ} (h : i < 990) : (wI i).val = 3 + i := by
  simp only [wI]; omega
theorem flatMap_single {α β : Type} (g : α → β) (l : List α) :
    (l.flatMap fun j => [g j]) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]
theorem lx_setLx (r : Regs w 1021) {i : ℕ} (hi : i < 2 ^ w) : lxOf (setLx r i) = i := by
  simp [lxOf, setLx, Word.ofNat, Nat.mod_eq_of_lt hi]
theorem ldW_zero (sb : ℕ) (r : Regs w 1021) (mem : Mem w) : ldW sb r mem 0 = r := by
  funext j; simp only [ldW]; rw [if_neg (by omega)]
theorem ld_succ (sb : ℕ) (r : Regs w 1021) (mem : Mem w) (j : ℕ) (hj : j < 990) :
    setLx (Function.update (setLx (ldW sb r mem j) j) (wI j) (mem (sb + j))) (j + 1) =
      setLx (ldW sb r mem (j + 1)) (j + 1) := by
  have hw := wI_val hj
  funext i
  by_cases h1 : i = lxR
  · subst h1; simp only [setLx, Function.update_self]
  · simp only [setLx]
    rw [Function.update_of_ne h1, Function.update_of_ne h1]
    by_cases h2 : i = wI j
    · subst h2
      rw [Function.update_self]
      simp only [ldW]
      rw [if_pos (by rw [hw]; omega), hw]
      congr 1; omega
    · rw [Function.update_of_ne h2, Function.update_of_ne h1]
      simp only [ldW]
      have : i.val ≠ 3 + j := fun e => h2 (Fin.ext (by rw [e, hw]))
      split_ifs <;> first | rfl | omega
section loops
variable (N : Machine w 1021) (O : Oracle w) (sb : ℕ) (nxt : Regs w 1021 → Regs w 1021)
  (hw : 990 < 2 ^ w)
include hw in
theorem det_ld (r0 : Regs w 1021) (mem : Mem w)
    (hL : ∀ i ≤ 990, N.step (setLx (ldW sb r0 mem i) i) = ldOp sb nxt (setLx (ldW sb r0 mem i) i)) :
    DetExec N O (setLx r0 0) mem (nxt (setLx (ldW sb r0 mem 990) 990)) mem (ldTr sb 990) 991 := by
  have hit : ∀ j < 990, DetExec N O (setLx (ldW sb r0 mem j) j) mem
      (setLx (ldW sb r0 mem (j + 1)) (j + 1)) mem [(false, sb + j)] 1 := by
    intro j hj
    have hx := lx_setLx (ldW sb r0 mem j) (i := j) (by omega)
    have hst : N.step (setLx (ldW sb r0 mem j) j) = .read (sb + j)
        (fun v => setLx (Function.update (setLx (ldW sb r0 mem j) j) (wI j) v) (j + 1)) := by
      rw [hL j (by omega), ldOp, if_pos (by omega), hx]
    have := DetExec.read (O := O) hst (DetExec.refl _ mem)
    rw [ld_succ sb r0 mem j hj] at this
    exact this
  have h1 := DetExec.iter (M := N) (O := O) (fun j => setLx (ldW sb r0 mem j) j) (fun _ => mem)
    (fun j => [(false, sb + j)]) 1 990 hit
  have hst : N.step (setLx (ldW sb r0 mem 990) 990) =
      .sample 1 Nat.one_pos (fun _ => nxt (setLx (ldW sb r0 mem 990) 990)) := by
    rw [hL 990 le_rfl, ldOp, if_neg (by rw [lx_setLx _ (by omega)]; omega)]
  have h2 := DetExec.skip (O := O) hst (DetExec.refl _ mem)
  have := h1.trans h2
  simp only [ldW_zero] at this
  refine this.cast ?_ (by norm_num)
  rw [List.append_nil, flatMap_single]; rfl
end loops
theorem ph_setPh (r : Regs w 1021) {k : ℕ} (hk : k < 2 ^ w) : (setPh r k phR).val = k := by
  simp [setPh, Word.ofNat, Nat.mod_eq_of_lt hk]
end Headline.CCall
end
section
set_option autoImplicit false
namespace Headline.XLoop
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall
variable {w : ℕ}
theorem dctl_props : ∀ (q : List (LIns (DS w) w)) (r : Regs w 1021) (hs : Hist w),
    pcOf r + q.length < 2 ^ w →
      Stab (dctl q r hs) r ∧ pcOf (dctl q r hs) = pcOf r + q.length ∧
        (mdOf r = 0 → mdOf (dctl q r hs) = 0) := by
  intro q
  induction q with
  | nil => intro r hs _; exact ⟨fun _ _ _ _ _ _ => rfl, by simp [dctl], fun h => h⟩
  | cons i q ih =>
    intro r hs hk
    simp only [List.length_cons] at hk
    cases i with
    | up u =>
      simp only [dctl]
      obtain ⟨h1, h2, h3⟩ := ih (setPc (setDS r (u (getDS r))) (pcOf r + 1)) hs
        (by rw [pc_setPc _ (by omega)]; omega)
      refine ⟨stab_trans h1 (stab_trans (stab_setPc _ _) (stab_setDS _ _)), ?_, fun hm => h3 ?_⟩
      · rw [h2, pc_setPc _ (by omega)]; simp; omega
      · rw [md_setPc, md_setDS, hm]
    | rd a u =>
      simp only [dctl]
      set r1 := dstepR r (u (getDS r) (hs.headD (Word.zero w, [])).1)
        (gcnt r + (hs.headD (Word.zero w, [])).2.length) (pcOf r + 1)
      have hs1 : Stab r1 r := stab_trans (stab_setMd _ _) (stab_trans (stab_setPc _ _)
        (stab_trans (stab_setDS _ _) (stab_setG _ _)))
      have hp1 : pcOf r1 = pcOf r + 1 := pc_dstepR _ _ _ _ (by omega)
      have hm1 : mdOf r1 = 0 := md_setMd _ (Nat.two_pow_pos w)
      obtain ⟨h1, h2, h3⟩ := ih r1 hs.tail (by rw [hp1]; omega)
      exact ⟨stab_trans h1 hs1, by rw [h2, hp1]; simp; omega, fun _ => h3 hm1⟩
    | wr a v u =>
      simp only [dctl]
      set r1 := dstepR r (u (getDS r)) (gcnt r + (hs.headD (Word.zero w, [])).2.length) (pcOf r + 1)
      have hs1 : Stab r1 r := stab_trans (stab_setMd _ _) (stab_trans (stab_setPc _ _)
        (stab_trans (stab_setDS _ _) (stab_setG _ _)))
      have hp1 : pcOf r1 = pcOf r + 1 := pc_dstepR _ _ _ _ (by omega)
      have hm1 : mdOf r1 = 0 := md_setMd _ (Nat.two_pow_pos w)
      obtain ⟨h1, h2, h3⟩ := ih r1 hs.tail (by rw [hp1]; omega)
      exact ⟨stab_trans h1 hs1, by rw [h2, hp1]; simp; omega, fun _ => h3 hm1⟩
section loop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w) (F : ℕ)
noncomputable def dkG (G : Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace)))
    (p : List (LIns (DS w) w)) (r : Regs w 1021) (mem : Mem w) :
    Option (Regs w 960 × Mem w × Hist w) → PMF (Option (Regs w 1021 × Mem w × Trace))
  | none => PMF.pure none
  | some (rP, mP, hs) =>
    if gok Sp C (gcnt r) hs = true then
      (G (ext (dctl p r hs) rP) (merge base Sp mem mP)).map (Machine.appendOut (relT base (trs hs)))
    else PMF.pure none
theorem dk_eq (f2 : ℕ) (p : List (LIns (DS w) w)) (r : Regs w 1021) (mem : Mem w) :
    dk N O f2 base Sp C p r mem = dkG base Sp C (N.run O f2) p r mem := by
  funext o; rcases o with _ | ⟨rP, mP, hs⟩ <;> rfl
end loop
end Headline.XLoop
end
section
set_option autoImplicit false
namespace Headline.Flat
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop
variable {w : ℕ}
section frame
variable {σ : Type} {K : ℕ} (M : Machine w K) (O : Oracle w) (fP NP : ℕ) (hNP : 0 < NP)
theorem pexec_frame : ∀ (p : List (LIns σ w)) (s : σ) (r : Regs w K) (m : Mem w) (r' : Regs w K)
    (m' : Mem w) (hs : Hist w), some (r', m', hs) ∈ (pexec M O fP NP hNP p s r m).support →
      ∀ a, (∀ x ∈ hs, ∀ e ∈ x.2, e.1 = true → e.2 ≠ a) → m' a = m a := by
  intro p
  induction p with
  | nil =>
    intro s r m r' m' hs h a _
    simp only [pexec, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [h.2.1]
  | cons i q ih =>
    intro s r m r' m' hs h a ha
    cases i with
    | up u => exact ih _ _ _ _ _ _ h a ha
    | rd b u =>
      simp only [pexec, PMF.mem_support_bind_iff] at h
      obtain ⟨o, ho1, ho⟩ := h
      rcases o with _ | ⟨r1, m1, t1⟩
      · simp at ho
      · simp only [PMF.support_map, Set.mem_image] at ho
        obtain ⟨x, hx, hx'⟩ := ho
        rcases x with _ | ⟨r2, m2, h2⟩
        · simp at hx'
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
          obtain ⟨-, e2, e3⟩ := hx'
          subst e2 e3
          rw [ih _ _ _ _ _ _ hx a (fun x hx' => ha x (List.mem_cons_of_mem _ hx')),
            run_frame M O fP _ _ r1 m1 t1 ho1 a (ha _ List.mem_cons_self)]
    | wr b v u =>
      simp only [pexec, PMF.mem_support_bind_iff] at h
      obtain ⟨o, ho1, ho⟩ := h
      rcases o with _ | ⟨r1, m1, t1⟩
      · simp at ho
      · simp only [PMF.support_map, Set.mem_image] at ho
        obtain ⟨x, hx, hx'⟩ := ho
        rcases x with _ | ⟨r2, m2, h2⟩
        · simp at hx'
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
          obtain ⟨-, e2, e3⟩ := hx'
          subst e2 e3
          rw [ih _ _ _ _ _ _ hx a (fun x hx' => ha x (List.mem_cons_of_mem _ hx')),
            run_frame M O fP _ _ r1 m1 t1 ho1 a (ha _ List.mem_cons_self)]
end frame
theorem gok_addr (Sp C : ℕ) : ∀ (g : ℕ) (hs : Hist w), gok Sp C g hs = true →
    ∀ x ∈ hs, ∀ e ∈ x.2, e.2 < Sp := by
  intro g hs
  induction hs generalizing g with
  | nil => intro _ x hx; simp at hx
  | cons y hs ih =>
    intro h x hx e he
    simp only [gok, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.1 e he
    · exact ih _ h.2 x hx e he
end Headline.Flat
end
section
set_option autoImplicit false
namespace Headline.BCall
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.CCall
variable {w : ℕ}
section gen
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
noncomputable def pcW (c : GCallS w 990) (tpre : Trace)
    (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (F : ℕ)
    (rL : Regs w 1021) (memL : Mem w) (f : ℕ) : PMF (Option (Regs w 1021 × Mem w × Trace)) :=
  (c.M.run O f (rd hC9 rL) (view c.base c.Sp memL)).bind fun
    | none => PMF.pure none
    | some (ri, mi, ti) =>
      if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt rL + ti.length ≤ c.C then
        (N.run O F (post (gpost c rL ri ti.length) (merge c.base c.Sp memL mi)).1
          (post (gpost c rL ri ti.length) (merge c.base c.Sp memL mi)).2.1).map
          (Machine.appendOut (tpre ++ (relT c.base ti ++
            (post (gpost c rL ri ti.length) (merge c.base c.Sp memL mi)).2.2)))
      else PMF.pure none
include hsel hdep in
theorem pcall_ge (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (F f kpre kpost : ℕ)
    (r0 rL : Regs w 1021) (mem memL : Mem w) (tpre : Trace)
    (hpre : DetExec N O r0 mem rL memL tpre kpre) (hselL : sel rL = some c)
    (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
    (hpost : ∀ (ri : Regs w 990) (k : ℕ) (m : Mem w),
      DetExec N O (gpost c rL ri k) m (post (gpost c rL ri k) m).1 (post (gpost c rL ri k) m).2.1
        (post (gpost c rL ri k) m).2.2 kpost) :
    LeS (pcW N O c tpre post F rL memL f) (N.run O (kpre + (f + 1 + (kpost + F))) r0 mem) := by
  rw [run_det hpre]
  have hge := run_gcall_ge hC9 (le_refl 990) N sel hsel hdep O c hC (kpost + F) f rL memL hselL
  have e : pcW N O c tpre post F rL memL f =
      ((c.M.run O f (rd hC9 rL) (view c.base c.Sp memL)).bind (gcontK N O (kpost + F) c rL memL)).map
        (Machine.appendOut tpre) := by
    rw [PMF.map_bind]
    simp only [pcW]
    congr 1; funext o
    rcases o with _ | ⟨ri, mi, ti⟩
    · simp [gcontK, Machine.appendOut, PMF.pure_map]
    · simp only [gcontK]
      split_ifs with hg
      · rw [run_det (hpost ri ti.length (merge c.base c.Sp memL mi)), PMF.map_comp, PMF.map_comp,
          appendOut_appendOut, appendOut_appendOut, List.append_assoc]
      · simp [Machine.appendOut, PMF.pure_map]
  rw [e]
  exact leS_map _ _ hge _
end gen
end Headline.BCall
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
end OblivRAMLib
end
section
set_option autoImplicit false
namespace Headline.Seg
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat
variable {w : ℕ}
abbrev Cont (w : ℕ) := Regs w 1021 → Mem w → PMF (Option (Regs w 1021 × Mem w × Trace))
structure PhS (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop) where
  W : Cont w → Cont w
  k : ℕ
  mono : ∀ G G' : Cont w, (∀ r m, Q r → LeS (G r m) (G' r m)) →
    ∀ r m, P r → LeS (W G r m) (W G' r m)
  dom : ∀ F r m, P r → LeS (W (N.run O F) r m) (N.run O (k + F) r m)
section ops
variable {N : Machine w 1021} {O : Oracle w} {P Q R : Regs w 1021 → Prop}
def PhS.comp (s1 : PhS N O P Q) (s2 : PhS N O Q R) : PhS N O P R where
  W G := s1.W (s2.W G)
  k := s1.k + s2.k
  mono G G' h r m hp := s1.mono _ _ (fun r m hq => s2.mono G G' h r m hq) r m hp
  dom F r m hp := by
    refine leS_trans (s1.mono _ _ (fun r m hq => s2.dom F r m hq) r m hp) ?_
    rw [Nat.add_assoc]; exact s1.dom (s2.k + F) r m hp
def PhS.idS (P : Regs w 1021 → Prop) : PhS N O P P where
  W G := G
  k := 0
  mono _ _ h r m hp := h r m hp
  dom F r m _ := by rw [Nat.zero_add]; exact leS_refl _
def PhS.chain (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) :
    ∀ n, PhS N O (I 0) (I n)
  | 0 => PhS.idS (I 0)
  | n + 1 => (PhS.chain I s n).comp (s n)
end ops
noncomputable def PhS.det (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop) (k : ℕ)
    (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 (d r m).2.1 (d r m).2.2 k)
    (hQ : ∀ r m, P r → Q (d r m).1) : PhS N O P Q where
  W G r m := (G (d r m).1 (d r m).2.1).map (Machine.appendOut (d r m).2.2)
  k := k
  mono G G' h r m hp := leS_map _ _ (h _ _ (hQ r m hp)) _
  dom F r m hp := by rw [run_det (hd r m hp) F]; exact leS_refl _
section loop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w)
theorem dfuel_add (fP : ℕ) : ∀ (f2 : ℕ) (q : List (LIns (DS w) w)),
    dfuel f2 fP q = dfuel 0 fP q + f2 := by
  intro f2 q
  induction q with
  | nil => simp [dfuel]
  | cons i q ih => cases i <;> simp only [dfuel, ih] <;> omega
end loop
section dop
variable (N : Machine w 1021) (O : Oracle w) (fP : ℕ) (MP : Machine w 960) (base Sp C NP : ℕ)
  (hNP : 0 < NP) (p : List (LIns (DS w) w)) (InD : Regs w 1021 → Prop)
  (hInD : ∀ r r', Stab r r' → InD r' → InD r)
  (hst : ∀ r, InD r → (pcOf r < p.length ∨ mdOf r = 1) → N.step r = dopOp MP base Sp C NP hNP p r)
  (hw : 1 ≤ w) (hlen : p.length < 2 ^ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) p s)
include hInD hlen in
theorem dkG_mono (G G' : Cont w)
    (hG : ∀ r m, (InD r ∧ pcOf r = p.length ∧ mdOf r = 0) → LeS (G r m) (G' r m))
    (r : Regs w 1021) (mem : Mem w) (hD : InD r) (hpc : pcOf r = 0) (hm : mdOf r = 0) :
    ∀ o, LeS (dkG base Sp C G p r mem o) (dkG base Sp C G' p r mem o) := by
  intro o
  rcases o with _ | ⟨rP, mP, hs⟩
  · exact leS_refl _
  · simp only [dkG]
    split_ifs
    · refine leS_map _ _ (hG _ _ ?_) _
      obtain ⟨d1, d2, d3⟩ := dctl_props p r hs (by rw [hpc]; simpa using hlen)
      exact ⟨hInD _ _ (stab_ext _ _) (hInD _ _ d1 hD), by rw [pc_ext, d2, hpc, Nat.zero_add],
        by rw [md_ext]; exact d3 hm⟩
    · exact leS_refl _
include hInD hst hw hlen hC hI in
noncomputable def PhS.dop : PhS N O (fun r => InD r ∧ pcOf r = 0 ∧ mdOf r = 0)
    (fun r => InD r ∧ pcOf r = p.length ∧ mdOf r = 0) where
  W G r m := (pexec MP O fP NP hNP p (getDS r) (rd hP r) (view base Sp m)).bind
    (dkG base Sp C G p r m)
  k := dfuel 0 fP p
  mono G G' h r m hp := leS_bind _ _ _ (dkG_mono base Sp C p InD hInD hlen G G' h r m hp.1 hp.2.1 hp.2.2)
  dom F r m hp := by
    rw [← dk_eq N O base Sp C F p r m, ← dfuel_add]
    exact dop_ge_pexec N O F fP MP base Sp C NP hNP p InD hInD hst hw hlen hC p r m hp.1 hp.2.2
      (by rw [hp.2.1]; rfl) (hI _ (bd_getDS r))
end dop
section comb
theorem setLx_self (r : Regs w 1021) (h : lxOf r = 0) : setLx r 0 = r := by
  funext i
  simp only [setLx, Function.update_apply]
  split_ifs with hi
  · subst hi; exact Fin.ext (by simp only [Word.ofNat]; rw [Nat.zero_mod]; exact h.symm)
  · rfl
end comb
end Headline.Seg
end
section
set_option autoImplicit false
namespace Headline.Access
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg
variable {w : ℕ}
theorem step_nd (a : APar w) (r : Regs w 1021) (h : ¬ IsDead r) : (oramM a).step r = accStep a r := by
  simp only [oramM, deadM, accB]; rw [if_neg h]
def Disp (r r' : Regs w 1021) : Prop :=
  r phR = r' phR ∧ r lvR = r' lvR ∧ r ctLo = r' ctLo ∧ r ctHi = r' ctHi ∧ r deadR = r' deadR
theorem disp_trans {r r' r'' : Regs w 1021} (h : Disp r r') (h' : Disp r' r'') : Disp r r'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.1.trans h'.2.2.2.1,
    h.2.2.2.2.trans h'.2.2.2.2⟩
theorem disp_of (r r' : Regs w 1021) (h : ∀ i : Fin (1021 + 3), i = phR ∨ i = lvR ∨ i = ctLo ∨
    i = ctHi ∨ i = deadR → r i = r' i) : Disp r r' :=
  ⟨h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp), h _ (by simp)⟩
theorem disp_upd (r : Regs w 1021) (i : Fin (1021 + 3)) (v : Word w) (h1 : i ≠ phR) (h2 : i ≠ lvR)
    (h3 : i ≠ ctLo) (h4 : i ≠ ctHi) (h5 : i ≠ deadR) : Disp (Function.update r i v) r := by
  refine disp_of _ _ fun j hj => ?_
  rw [Function.update_of_ne]
  rintro rfl
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp_all
theorem disp_hi (r r' : Regs w 1021) (h : ∀ i : Fin (1021 + 3), 993 ≤ i.val → i ≠ gLo → i ≠ gHi →
    i ≠ lxR → i ≠ pcR → i ≠ mdR → r i = r' i) : Disp r r' :=
  disp_of r r' fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      exact h _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
theorem disp_setLx (r : Regs w 1021) (i : ℕ) : Disp (setLx r i) r :=
  disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)
theorem disp_setG (r : Regs w 1021) (x : ℕ) : Disp (setG r x) r :=
  disp_trans (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (disp_upd _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide))
theorem disp_setIn (r : Regs w 1021) (x : Fin 3 → Word w) : Disp (setIn r x) r :=
  disp_hi _ _ fun i hi _ _ _ _ _ => by simp only [setIn]; rw [dif_neg (by omega)]
theorem disp_ldW (sb : ℕ) (r : Regs w 1021) (mem : Mem w) {k : ℕ} (hk : k ≤ 990) :
    Disp (ldW sb r mem k) r :=
  disp_hi _ _ fun i hi _ _ _ _ _ => by simp only [ldW]; rw [if_neg (by omega)]
theorem disp_ext {K : ℕ} (hK : K ≤ 990) (r : Regs w 1021) (x : Regs w K) :
    Disp (ext r x) r :=
  disp_hi _ _ fun i hi _ _ _ _ _ => ext_hi r x i (by omega)
theorem disp_of_hiEqG {r r' : Regs w 1021} (h : HiEqG 990 r r') : Disp r r' :=
  disp_of r r' fun i hi => by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact h _ (by decide) (by decide) (by decide)
section readers
variable {r r' : Regs w 1021} (h : Disp r r')
include h
theorem Disp.ph : phOf r = phOf r' := by unfold phOf; rw [h.1]
theorem Disp.lv : lvOf r = lvOf r' := by unfold lvOf; rw [h.2.1]
theorem Disp.ctr : ctrOf r = ctrOf r' := by unfold ctrOf; rw [h.2.2.1, h.2.2.2.1]
theorem Disp.dead : IsDead r ↔ IsDead r' := by unfold IsDead; rw [h.2.2.2.2]
end readers
theorem ph_set (r : Regs w 1021) {k : ℕ} (hk : k < 2 ^ w) : phOf (setPh r k) = k := ph_setPh r hk
theorem lv_setPh (r : Regs w 1021) (k : ℕ) : lvOf (setPh r k) = lvOf r := by
  simp only [lvOf, setPh]; rw [Function.update_of_ne (by decide)]
theorem ctr_setPh (r : Regs w 1021) (k : ℕ) : ctrOf (setPh r k) = ctrOf r := by
  simp only [ctrOf, setPh]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
theorem dead_setPh (r : Regs w 1021) (k : ℕ) : IsDead (setPh r k) ↔ IsDead r := by
  simp only [IsDead, setPh]; rw [Function.update_of_ne (by decide)]
theorem lx_setPh (r : Regs w 1021) (k : ℕ) : lxOf (setPh r k) = lxOf r := by
  simp only [lxOf, setPh]; rw [Function.update_of_ne (by decide)]
theorem lv_set (r : Regs w 1021) {k : ℕ} (hk : k < 2 ^ w) : lvOf (setLv r k) = k := by
  simp [lvOf, setLv, Word.ofNat, Nat.mod_eq_of_lt hk]
theorem ph_setLv (r : Regs w 1021) (k : ℕ) : phOf (setLv r k) = phOf r := by
  simp only [phOf, setLv]; rw [Function.update_of_ne (by decide)]
theorem ctr_setLv (r : Regs w 1021) (k : ℕ) : ctrOf (setLv r k) = ctrOf r := by
  simp only [ctrOf, setLv]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
theorem dead_setLv (r : Regs w 1021) (k : ℕ) : IsDead (setLv r k) ↔ IsDead r := by
  simp only [IsDead, setLv]; rw [Function.update_of_ne (by decide)]
theorem lx_setLv (r : Regs w 1021) (k : ℕ) : lxOf (setLv r k) = lxOf r := by
  simp only [lxOf, setLv]; rw [Function.update_of_ne (by decide)]
theorem lx_setLx' (r : Regs w 1021) : lxOf (setLx r 0) = 0 := by
  simp [lxOf, setLx, Word.ofNat]
theorem ok_of_disp {c : ℕ} {r r' : Regs w 1021} (h : Disp r r') (h' : Ok c r') : Ok c r :=
  ⟨fun hd => h'.1 (h.dead.1 hd), h.ctr.trans h'.2⟩
theorem ok_setPh {c : ℕ} (r : Regs w 1021) (k : ℕ) (h : Ok c r) : Ok c (setPh r k) :=
  ⟨fun hd => h.1 ((dead_setPh r k).1 hd), (ctr_setPh r k).trans h.2⟩
theorem ok_setLv {c : ℕ} (r : Regs w 1021) (k : ℕ) (h : Ok c r) : Ok c (setLv r k) :=
  ⟨fun hd => h.1 ((dead_setLv r k).1 hd), (ctr_setLv r k).trans h.2⟩
noncomputable def PhS.skip (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop)
    (u : Regs w 1021 → Regs w 1021) (hst : ∀ r, P r → N.step r = skipOp (u r))
    (hQ : ∀ r, P r → Q (u r)) : PhS N O P Q :=
  PhS.det N O P Q 1 (fun r m => (u r, m, []))
    (fun r _ hp => DetExec.skip (hst r hp) (DetExec.refl _ _)) (fun r _ hp => hQ r hp)
noncomputable def PhS.bot (N : Machine w 1021) (O : Oracle w) (P Q : Regs w 1021 → Prop) :
    PhS N O P Q where
  W _ _ _ := PMF.pure none
  k := 0
  mono _ _ _ _ _ _ := leS_refl _
  dom _ _ _ _ := leS_none _
end Headline.Access
end
section
set_option autoImplicit false
namespace Headline.Tape
open OblivRAM OblivRAMLib
variable {w K : ℕ}
theorem unif_map_fst {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    (PMF.uniformOfFintype (α × β)).map Prod.fst = PMF.uniformOfFintype α := by
  rw [uniform_prod, PMF.map_bind]
  have : ∀ a : α, ((PMF.uniformOfFintype β).map (Prod.mk a)).map Prod.fst = PMF.pure a := by
    intro a; rw [PMF.map_comp]; exact PMF.map_const _ _
  simp only [this, PMF.bind_pure]
theorem unif_pi_eval {α : Type*} [Fintype α] [DecidableEq α] (β : α → Type*)
    [∀ a, Fintype (β a)] [∀ a, Nonempty (β a)] (a : α) :
    (PMF.uniformOfFintype ((x : α) → β x)).map (fun g => g a) = PMF.uniformOfFintype (β a) := by
  rw [← uniform_map_equiv (Equiv.piSplitAt a β).symm, PMF.map_comp]
  have : ((fun g : (x : α) → β x => g a) ∘ ⇑(Equiv.piSplitAt a β).symm) = Prod.fst := by
    funext p; simp [Equiv.piSplitAt]
  rw [this, unif_map_fst]
theorem unif_tape_succ {C : Type*} [Fintype C] [Nonempty C] {γ : Type*} (f : ℕ)
    (G : C → (Fin f → C) → γ) :
    (PMF.uniformOfFintype (Fin (f + 1) → C)).map (fun t => G (t 0) (Fin.tail t)) =
      (PMF.uniformOfFintype C).bind fun c => (PMF.uniformOfFintype (Fin f → C)).map (G c) := by
  rw [← uniform_map_equiv (Fin.consEquiv (fun _ : Fin (f + 1) => C)), PMF.map_comp]
  have : ((fun t : Fin (f + 1) → C => G (t 0) (Fin.tail t)) ∘ ⇑(Fin.consEquiv fun _ => C)) =
      fun p => G p.1 p.2 := by
    funext p; simp [Fin.consEquiv]
  rw [this, uniform_prod, PMF.map_bind]
  congr 1; funext c; rw [PMF.map_comp]; rfl
theorem detRun_succ_halt {M : Machine w K} (O : Oracle w) (f : ℕ) (t : Fin (f + 1) → Coin M)
    (r : Regs w K) (mem : Mem w) (hs : M.step r = .halt) :
    detRun M O (f + 1) t r mem = some (r, mem, []) := by
  rw [detRun]; split <;> rename_i heq <;> rw [hs] at heq <;> cases heq
theorem run_tape (M : Machine w K) (O : Oracle w) :
    ∀ (f : ℕ) (r : Regs w K) (mem : Mem w),
      M.run O f r mem = (PMF.uniformOfFintype (Fin f → Coin M)).map (fun t => detRun M O f t r mem) := by
  intro f
  induction f with
  | zero =>
    intro r mem
    rw [Machine.run_zero]
    exact (PMF.map_const _ _).symm
  | succ f ih =>
    intro r mem
    have hG : (fun t : Fin (f + 1) → Coin M => detRun M O (f + 1) t r mem) =
        fun t => (fun (c : Coin M) (t' : Fin f → Coin M) =>
          detRun M O (f + 1) (Fin.cons c t' : Fin (f + 1) → Coin M) r mem) (t 0) (Fin.tail t) := by
      funext t; simp only [Fin.cons_self_tail]
    rw [hG, unif_tape_succ (C := Coin M) f (fun (c : Coin M) (t' : Fin f → Coin M) =>
      detRun M O (f + 1) (Fin.cons c t' : Fin (f + 1) → Coin M) r mem)]
    cases hs : M.step r with
    | halt =>
      rw [Machine.run_succ_halt M O f r mem hs]
      have : ∀ (c : Coin M) (t' : Fin f → Coin M),
          detRun M O (f + 1) (Fin.cons c t' : Fin (f + 1) → Coin M) r mem = some (r, mem, []) :=
        fun c t' => detRun_succ_halt O f _ r mem hs
      simp only [this, PMF.bind_const]
      exact (PMF.map_const _ _).symm
    | read a nx =>
      rw [Machine.run_succ_read M O f r mem hs, ih, PMF.map_comp]
      have : ∀ (c : Coin M) (t' : Fin f → Coin M),
          detRun M O (f + 1) (Fin.cons c t' : Fin (f + 1) → Coin M) r mem =
            (detRun M O f t' (nx (mem a)) mem).map fun x => (x.1, x.2.1, (false, a) :: x.2.2) := by
        intro c t'; rw [detRun]; split <;> rename_i heq <;> rw [hs] at heq <;> (cases heq; try rfl)
      simp only [this]
      rw [PMF.bind_const]; rfl
    | write a v nx =>
      rw [Machine.run_succ_write M O f r mem hs, ih, PMF.map_comp]
      have : ∀ (c : Coin M) (t' : Fin f → Coin M),
          detRun M O (f + 1) (Fin.cons c t' : Fin (f + 1) → Coin M) r mem =
            (detRun M O f t' nx (Function.update mem a v)).map
              fun x => (x.1, x.2.1, (true, a) :: x.2.2) := by
        intro c t'; rw [detRun]; split <;> rename_i heq <;> rw [hs] at heq <;> (cases heq; try rfl)
      simp only [this]
      rw [PMF.bind_const]; rfl
    | query x nx =>
      rw [Machine.run_succ_query M O f r mem hs, ih]
      have : ∀ (c : Coin M) (t' : Fin f → Coin M),
          detRun M O (f + 1) (Fin.cons c t' : Fin (f + 1) → Coin M) r mem =
            detRun M O f t' (nx (O x)) mem := by
        intro c t'; rw [detRun]; split <;> rename_i heq <;> rw [hs] at heq <;> (cases heq; try rfl)
      simp only [this]
      rw [PMF.bind_const]
    | sample m hm nx =>
      rw [Machine.run_succ_sample M O f r mem hs]
      have hm' : msz M r = m := msz_of_sample hs
      have : ∀ (c : Coin M) (t' : Fin f → Coin M),
          detRun M O (f + 1) (Fin.cons c t' : Fin (f + 1) → Coin M) r mem =
            detRun M O f t' (nx (Fin.cast hm' (c r))) mem := by
        intro c t'; rw [detRun]; split <;> rename_i heq <;> rw [hs] at heq <;> (cases heq; try rfl)
      simp only [this]
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have : ∀ a, Nonempty (Fin (msz M a)) := fun a => ⟨⟨0, msz_pos M a⟩⟩
      have e : (PMF.uniformOfFintype (Coin M)).map (fun c => Fin.cast hm' (c r)) =
          PMF.uniformOfFintype (Fin m) := by
        rw [show (fun c : Coin M => Fin.cast hm' (c r)) = (finCongr hm') ∘ (fun c : Coin M => c r) from rfl,
          ← PMF.map_comp, unif_pi_eval (fun r => Fin (msz M r)) r, uniform_map_equiv]
      rw [← e, PMF.bind_map]
      congr 1; funext c
      simp only [Function.comp]
      rw [ih]
end Headline.Tape
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
inductive Md where
  | win (e : ℕ)
  | spl
section defs
variable (bP SpP sbP : ℕ)
def ovl (rP : Regs w 960) (m : Mem w) : Mem w := fun x =>
  if h : sbP ≤ x ∧ x < sbP + 960 then rP ⟨x - sbP + 3, by omega⟩ else m x
def instR (r : Regs w 1021) (rP : Regs w 960) : Regs w 1021 := fun i =>
  if h : 3 ≤ i.val ∧ i.val < 963 then rP ⟨i.val, by omega⟩ else r i
def inst : Md → Regs w 1021 → Mem w → Regs w 960 → Mem w → Regs w 1021 × Mem w
  | .win _, r, m, rP, mP => (instR r rP, merge bP SpP m mP)
  | .spl, r, m, rP, mP => (r, ovl sbP rP (merge bP SpP m mP))
def HiEq (r r' : Regs w 1021) : Prop := ∀ i : Fin (1021 + 3), 963 ≤ i.val → r i = r' i
def JR : Md → Regs w 1021 → Mem w → Regs w 960 → Mem w → Regs w 1021 → Mem w → Prop
  | .win e, rh, mh, rP, mP, r, m => HiEq r rh ∧ (∀ i : Fin (1021 + 3), i.val < e → i.val < 3 → r i = rh i) ∧
      (∀ i : Fin (1021 + 3), (h : 3 ≤ i.val ∧ i.val < 963) → r i = rP ⟨i.val, by omega⟩) ∧
      ∀ x, (x < sbP ∨ sbP + 990 ≤ x) → m x = merge bP SpP mh mP x
  | .spl, rh, mh, rP, mP, r, m => HiEq r rh ∧ m = ovl sbP rP (merge bP SpP mh mP)
def HZ (mP : Mem w) : Prop := ∀ a, SpP ≤ a → mP a = Word.zero w
theorem jr_inst (md : Md) (rh : Regs w 1021) (mh : Mem w) (rP : Regs w 960) (mP : Mem w) :
    JR bP SpP sbP md rh mh rP mP (inst bP SpP sbP md rh mh rP mP).1
      (inst bP SpP sbP md rh mh rP mP).2 := by
  cases md with
  | win e =>
    refine ⟨fun i hi => ?_, fun i _ hi => ?_, fun i h => ?_, fun x _ => rfl⟩
    · simp only [inst, instR]; rw [dif_neg (by omega)]
    · simp only [inst, instR]; rw [dif_neg (by omega)]
    · simp only [inst, instR]; rw [dif_pos h]
  | spl => exact ⟨fun _ _ => rfl, rfl⟩
def JIns (md : Md) (Q : Regs w 1021 → Prop) (G : Cont w) : Prop :=
  ∀ rh mh rP mP r m, Q r → JR bP SpP sbP md rh mh rP mP r m → HZ SpP mP →
    G r m = G (inst bP SpP sbP md rh mh rP mP).1 (inst bP SpP sbP md rh mh rP mP).2
def QI (md : Md) (Q : Regs w 1021 → Prop) : Prop :=
  ∀ rh mh rP mP r m, JR bP SpP sbP md rh mh rP mP r m → Q r → Q (inst bP SpP sbP md rh mh rP mP).1
noncomputable def kern (md : Md) (G : Cont w) :
    Option (CS w × Regs w 960 × Mem w × Hist w) → PMF (Option (Regs w 1021 × Mem w × Trace))
  | some ((some (rh, mh, t), _), rP, mP, _) =>
    (G (inst bP SpP sbP md rh mh rP mP).1 (inst bP SpP sbP md rh mh rP mP).2).map (appendOut t)
  | _ => PMF.pure none
end defs
section form
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  {N : Machine w 1021} {O : Oracle w}
def PForm {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) (mi mo : Md) (n : ℕ) : Prop :=
  ∃ (V : Type) (ν : PMF V) (prog : V → List (PIns (CS w) w)),
    (∀ v, cntQ (prog v) = n) ∧
    (∀ v y rP mP x' rP' mP' hs,
      some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog v) (none, y) rP mP).support → x'.1 = none) ∧
    (∀ rh mh rP mP r m t0 y, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
      ∀ v x' rP' mP' hs rh' mh' t',
        some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog v) (some (rh, mh, t0), y) rP mP).support →
        x'.1 = some (rh', mh', t') → Q (inst bP SpP sbP mo rh' mh' rP' mP').1 ∧ HZ SpP mP') ∧
    ∀ G : Cont w, JIns bP SpP sbP mo Q G →
      ∀ rh mh rP mP r m t0 y, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
        (S.W G r m).map (appendOut t0) =
          ν.bind fun v => (qexec MP O fP NP hNP (prog v) (some (rh, mh, t0), y) rP mP).bind
            (kern bP SpP sbP mo G)
theorem bind_const_supp {α β : Type*} (p : PMF α) (f : α → PMF β) (b : PMF β)
    (h : ∀ a ∈ p.support, f a = b) : p.bind f = b := by
  rw [bind_congr_supp' p f (fun _ => b) h, PMF.bind_const]
theorem PForm.jins {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {mi mo : Md} {n : ℕ}
    (h : PForm bP SpP sbP MP fP NP hNP S mi mo n) (hP : QI bP SpP sbP mi P) (G : Cont w)
    (hG : JIns bP SpP sbP mo Q G) : JIns bP SpP sbP mi P (S.W G) := by
  obtain ⟨V, ν, prog, -, -, -, hW⟩ := h
  intro rh mh rP mP r m hr hJ hz
  have e1 := hW G hG rh mh rP mP r m [] (getDS rh, []) hr hJ hz
  have e2 := hW G hG rh mh rP mP _ _ [] (getDS rh, []) (hP _ _ _ _ _ _ hJ hr)
    (jr_inst bP SpP sbP mi rh mh rP mP) hz
  rw [appendOut_nil, PMF.map_id] at e1 e2
  rw [e1, e2]
theorem supp_append (p q : List (PIns (CS w) w)) (s : CS w) (rP : Regs w 960) (mP : Mem w)
    (x' : CS w) (rP' : Regs w 960) (mP' : Mem w) (hs : Hist w)
    (h : some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (p ++ q) s rP mP).support) :
    ∃ x1 rP1 mP1 h1, some (x1, rP1, mP1, h1) ∈ (qexec MP O fP NP hNP p s rP mP).support ∧
      ∃ h2, some (x', rP', mP', h2) ∈ (qexec MP O fP NP hNP q x1 rP1 mP1).support := by
  rw [qexec_append, PMF.mem_support_bind_iff] at h
  obtain ⟨o, ho, h⟩ := h
  rcases o with _ | ⟨x1, rP1, mP1, h1⟩
  · simp [qk] at h
  · simp only [qk, PMF.support_map, Set.mem_image] at h
    obtain ⟨y, hy, hy'⟩ := h
    rcases y with _ | ⟨x2, rP2, mP2, h2⟩
    · simp at hy'
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hy'
      obtain ⟨rfl, rfl, rfl, -⟩ := hy'
      exact ⟨x1, rP1, mP1, h1, ho, h2, hy⟩
theorem kern_dead (md : Md) (G : Cont w) (p : List (PIns (CS w) w)) (y : DS w × Hist w)
    (rP : Regs w 960) (mP : Mem w)
    (hd : ∀ x' rP' mP' hs, some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP p (none, y) rP mP).support →
      x'.1 = none) (f : Option (CS w × Regs w 960 × Mem w × Hist w) → Option (CS w × Regs w 960 × Mem w × Hist w))
    (hf : ∀ o, (f o).map (fun z => z.1.1) = o.map (fun z => z.1.1)) :
    ((qexec MP O fP NP hNP p (none, y) rP mP).map f).bind (kern bP SpP sbP md G) = PMF.pure none := by
  rw [PMF.bind_map]
  refine bind_const_supp _ _ _ fun o ho => ?_
  have e := hf o
  rcases o with _ | ⟨x', rP', mP', hs⟩
  · rcases hfo : f none with _ | ⟨x2, a, b, c⟩
    · simp only [Function.comp, hfo]; rfl
    · rw [hfo] at e; simp at e
  · have hx := hd x' rP' mP' hs ho
    rcases hfo : f (some (x', rP', mP', hs)) with _ | ⟨x2, a, b, c⟩
    · simp only [Function.comp, hfo]; rfl
    · rw [hfo] at e
      simp only [Option.map_some, Option.some.injEq] at e
      rcases x2 with ⟨_ | ⟨rh, mh, t⟩, z⟩
      · simp only [Function.comp, hfo]; rfl
      · simp only at e; rw [hx] at e; cases e
theorem qexec_up1 (f : CS w → CS w) (s : CS w) (rP : Regs w 960) (mP : Mem w) :
    qexec MP O fP NP hNP [PIns.up f] s rP mP = PMF.pure (some (f s, rP, mP, [])) := rfl
theorem cntQ_liftD (p : List (LIns (DS w) w)) : cntQ (p.map liftD) = Dict.cnt p := by
  induction p with
  | nil => rfl
  | cons i p ih => cases i <;> simp [liftD, cntQ, Dict.cnt, ih]
theorem qexec_liftD : ∀ (p : List (LIns (DS w) w)) (a : Option (Regs w 1021 × Mem w × Trace))
    (s : DS w) (b : Hist w) (r : Regs w 960) (m : Mem w),
    qexec MP O fP NP hNP (p.map liftD) (a, s, b) r m =
      (pexec MP O fP NP hNP p s r m).map (Option.map fun z =>
        ((a, (aexec p s (z.2.2.map Prod.fst)).1, b ++ z.2.2), z.1, z.2.1, z.2.2)) := by
  intro p
  induction p with
  | nil => intro a s b r m; simp [qexec, pexec, PMF.pure_map, aexec]
  | cons i p ih =>
    intro a s b r m
    cases i with
    | up u => exact ih a (u s) b r m
    | rd aa u =>
      simp only [List.map_cons, liftD, qexec, pexec, PMF.map_bind]
      congr 1; funext o
      rcases o with _ | ⟨r1, m1, t1⟩
      · simp [PMF.pure_map]
      · dsimp only
        rw [ih, PMF.map_comp, PMF.map_comp]
        congr 1; funext x; rcases x with _ | ⟨a', b', c'⟩
        · rfl
        · simp [aexec]
    | wr aa v u =>
      simp only [List.map_cons, liftD, qexec, pexec, PMF.map_bind]
      congr 1; funext o
      rcases o with _ | ⟨r1, m1, t1⟩
      · simp [PMF.pure_map]
      · dsimp only
        rw [ih, PMF.map_comp, PMF.map_comp]
        congr 1; funext x; rcases x with _ | ⟨a', b', c'⟩
        · rfl
        · simp [aexec]
theorem cntQ_dopProg (p : List (LIns (DS w) w)) (C : ℕ) : cntQ (dopProg bP SpP p C) = Dict.cnt p := by
  simp only [dopProg, cntQ, cntQ_append, cntQ_liftD, Nat.add_zero]
theorem qexec_dopProg (p : List (LIns (DS w) w)) (C : ℕ) (x : CS w) (rP : Regs w 960) (mP : Mem w) :
    qexec MP O fP NP hNP (dopProg bP SpP p C) x rP mP =
      (pexec MP O fP NP hNP p (startU x).2.1 rP mP).bind fun
        | none => PMF.pure none
        | some (rP', mP', hs) => PMF.pure (some (finD bP SpP p C (x.1, (aexec p (startU x).2.1
            (hs.map Prod.fst)).1, hs), rP', mP', hs)) := by
  simp only [dopProg]
  show qexec MP O fP NP hNP (p.map liftD ++ [PIns.up (finD bP SpP p C)]) (startU x) rP mP = _
  rw [qexec_append, show startU x = (x.1, (startU x).2.1, []) from rfl, qexec_liftD, PMF.bind_map]
  congr 1; funext o
  rcases o with _ | ⟨rP', mP', hs⟩
  · rfl
  · simp only [Function.comp, Option.map_some, qk, List.nil_append]
    rw [qexec_up1, PMF.pure_map]
    simp
theorem pexec_congr0 {β : Type} (k : Option (Regs w 960 × Mem w × Hist w) → PMF β)
    (hk : ∀ r1 r2 m h, R0 r1 r2 → k (some (r1, m, h)) = k (some (r2, m, h))) :
    ∀ (p : List (LIns (DS w) w)) (s : DS w) (r1 r2 : Regs w 960) (m : Mem w), R0 r1 r2 →
      (pexec MP O fP NP hNP p s r1 m).bind k = (pexec MP O fP NP hNP p s r2 m).bind k := by
  intro p
  induction p with
  | nil => intro s r1 r2 m h; simp only [pexec, PMF.pure_bind]; exact hk r1 r2 m [] h
  | cons i p ih =>
    intro s r1 r2 m h
    cases i with
    | up u => exact ih (u s) r1 r2 m h
    | rd a u => simp only [pexec]; rw [setIn_R0 h]
    | wr a v u => simp only [pexec]; rw [setIn_R0 h]
theorem r_eq_ext {r rh : Regs w 1021} (h : HiEq r rh) : r = ext rh (rd hP r) := by
  funext i
  simp only [ext, rd]
  split_ifs with hi
  · rfl
  · exact h i (by omega)
theorem getDS_hi {r rh : Regs w 1021} (h : HiEq r rh) : getDS r = getDS rh := by
  rw [r_eq_ext h, getDS_ext]
theorem gcnt_hi {r rh : Regs w 1021} (h : HiEq r rh) : gcnt r = gcnt rh := by
  rw [r_eq_ext h, gcnt_ext (by norm_num)]
theorem jr_dop (p : List (LIns (DS w) w)) {r rh : Regs w 1021} {m mh mP : Mem w} (hs : Hist w)
    (rP' : Regs w 960) (mP' : Mem w) (hr : HiEq r rh)
    (hm : ∀ x, (x < sbP ∨ sbP + 990 ≤ x) → m x = merge bP SpP mh mP x) :
    JR bP SpP sbP (.win 0) (dctl p rh hs) mh rP' mP' (ext (dctl p r hs) rP') (merge bP SpP m mP') := by
  refine ⟨fun i hi => ?_, fun i hi _ => absurd hi (Nat.not_lt_zero _), fun i h => ?_, fun x hx => ?_⟩
  · rw [ext_hi _ _ i hi, r_eq_ext hr, dctl_ext, ext_hi _ _ i hi]
  · simp only [ext]; rw [dif_pos (by omega)]
  · have e := hm x hx
    simp only [merge] at e ⊢
    split_ifs with h1
    · rfl
    · rw [e, if_neg h1]
variable (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
include hdis
theorem view_jr {e : ℕ} {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} (h : JR bP SpP sbP (.win e) rh mh rP mP r m) (hz : HZ SpP mP) :
    view bP SpP m = mP := by
  funext a
  simp only [view]
  split_ifs with ha
  · rw [h.2.2.2 (bP + a) (by omega)]
    simp only [merge]; rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  · exact (hz a (by omega)).symm
omit hdis in
theorem rd_jr {e : ℕ} {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w}
    {r : Regs w 1021} {m : Mem w} (h : JR bP SpP sbP (.win e) rh mh rP mP r m) : R0 (rd hP r) rP := by
  intro i hi
  simp only [rd]
  exact h.2.2.1 (Fin.castLE (by norm_num) i) ⟨hi, by simp only [Fin.val_castLE]; have := i.isLt; omega⟩
omit hdis in
theorem hz_dop (p : List (LIns (DS w) w)) (C g : ℕ) (s : DS w) (r : Regs w 960) (mP : Mem w)
    (rP' : Regs w 960) (mP' : Mem w) (hs : Hist w)
    (h : some (rP', mP', hs) ∈ (pexec MP O fP NP hNP p s r mP).support) (hg : gok SpP C g hs = true)
    (hz : HZ SpP mP) : HZ SpP mP' := fun a ha =>
  (Flat.pexec_frame MP O fP NP hNP p s r mP rP' mP' hs h a fun x hx e he _ => by
    have := Flat.gok_addr SpP C g hs hg x hx e he; omega).trans (hz a ha)
omit hdis in
theorem instR_R0 (x : Regs w 1021) {r1 r2 : Regs w 960} (h : R0 r1 r2) : instR x r1 = instR x r2 := by
  funext i
  simp only [instR]
  split_ifs with hi
  · exact h _ hi.1
  · rfl
noncomputable def dK (G : Cont w) (p : List (LIns (DS w) w)) (C : ℕ) (rh : Regs w 1021) (mh : Mem w)
    (t0 : Trace) : Option (Regs w 960 × Mem w × Hist w) → PMF (Option (Regs w 1021 × Mem w × Trace))
  | none => PMF.pure none
  | some (rP', mP', hs) =>
    if gok SpP C (gcnt rh) hs = true then
      (G (instR (dctl p rh hs) rP') (merge bP SpP mh mP')).map (appendOut (t0 ++ relT bP (trs hs)))
    else PMF.pure none
omit hdis in
theorem rhs_dop (G : Cont w) (p : List (LIns (DS w) w)) (C : ℕ) (rh : Regs w 1021) (mh : Mem w)
    (t0 : Trace) (y : DS w × Hist w) (rP : Regs w 960) (mP : Mem w) :
    (qexec MP O fP NP hNP (dopProg bP SpP p C) (some (rh, mh, t0), y) rP mP).bind
        (kern bP SpP sbP (.win 0) G) =
      (pexec MP O fP NP hNP p (getDS rh) rP mP).bind (dK bP SpP G p C rh mh t0) := by
  rw [qexec_dopProg, PMF.bind_bind]
  congr 1; funext o
  rcases o with _ | ⟨rP', mP', hs⟩
  · show (PMF.pure none).bind _ = PMF.pure none
    rw [PMF.pure_bind]; rfl
  · simp only [PMF.pure_bind, finD, dK]
    split_ifs <;> rfl
variable (C : ℕ) (p : List (LIns (DS w) w)) (InD : Regs w 1021 → Prop)
  (hInD : ∀ r r', Stab r r' → InD r' → InD r)
  (hst : ∀ r, InD r → (pcOf r < p.length ∨ mdOf r = 1) → N.step r = dopOp MP bP SpP C NP hNP p r)
  (hw : 1 ≤ w) (hlen : p.length < 2 ^ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) p s)
omit hdis in
include hInD hlen in
theorem q_dop (r : Regs w 1021) (hr : InD r ∧ pcOf r = 0 ∧ mdOf r = 0) (hs : Hist w) (rP' : Regs w 960) :
    InD (ext (dctl p r hs) rP') ∧ pcOf (ext (dctl p r hs) rP') = p.length ∧
      mdOf (ext (dctl p r hs) rP') = 0 := by
  obtain ⟨d1, d2, d3⟩ := dctl_props p r hs (by rw [hr.2.1]; simpa using hlen)
  exact ⟨hInD _ _ (stab_ext _ _) (hInD _ _ d1 hr.1), by rw [pc_ext, d2, hr.2.1, Nat.zero_add],
    by rw [md_ext]; exact d3 hr.2.2⟩
end form
section ccall
open Headline.CCall
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) (N : Machine w 1021)
  (O : Oracle w)
variable (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r')
  (Pc Qc : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w)
  (hw : 990 < 2 ^ w) (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021)
  (hx : ∀ r, Pc r → lxOf r = 0)
  (hL : ∀ r mem, Pc r → ∀ i ≤ 990,
    N.step (setLx (ldW sb r mem i) i) = ldOp sb nxt (setLx (ldW sb r mem i) i))
  (hselL : ∀ r mem, Pc r → sel (nxt (setLx (ldW sb r mem 990) 990)) = some c)
  (hret : ∀ r, c.ret r lxR = Word.ofNat w 0)
  (hS : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ), ∀ i ≤ 990,
    N.step (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i) =
      svOp sb nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) i))
  (hQ : ∀ r mem, Pc r → ∀ (ri : Regs w 990) (k : ℕ),
    Qc (nxt2 (setLx (gpost c (nxt (setLx (ldW sb r mem 990) 990)) ri k) 990)))
  (hlay : ∀ x, ((sb ≤ x ∧ x < sb + 990) ∨ (c.base ≤ x ∧ x < c.base + c.Sp)) →
    (x < bP ∨ bP + SpP ≤ x) ∧ (x < sbP ∨ sbP + 960 ≤ x))
  (hnxt : ∀ x x' : Regs w 1021, (∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) → nxt x = nxt x')
theorem mem_spl {rP : Regs w 960} {m mh mP : Mem w} (hm : m = ovl sbP rP (merge bP SpP mh mP)) (x : ℕ)
    (h1 : x < bP ∨ bP + SpP ≤ x) (h2 : x < sbP ∨ sbP + 960 ≤ x) : m x = mh x := by
  rw [hm]; simp only [ovl, merge]; rw [dif_neg (by omega), if_neg (by omega)]
include hlay hnxt in
theorem rL_spl {rP : Regs w 960} {r rh : Regs w 1021} {m mh mP : Mem w} (hr : HiEq r rh)
    (hm : m = ovl sbP rP (merge bP SpP mh mP)) :
    nxt (setLx (ldW sb r m 990) 990) = nxt (setLx (ldW sb rh mh 990) 990) := by
  refine hnxt _ _ fun i hi => ?_
  simp only [setLx, Function.update_apply]
  split_ifs with h1
  · rfl
  · simp only [ldW]
    split_ifs with h2
    · exact mem_spl bP SpP sbP hm _ (hlay _ (Or.inl ⟨by omega, by omega⟩)).1
        (hlay _ (Or.inl ⟨by omega, by omega⟩)).2
    · exact hr i (by omega)
include hlay in
theorem view_spl {rP : Regs w 960} {m mh mP : Mem w} (hm : m = ovl sbP rP (merge bP SpP mh mP)) :
    view c.base c.Sp m = view c.base c.Sp mh := by
  funext a
  simp only [view]
  split_ifs with ha
  · exact mem_spl bP SpP sbP hm _ (hlay _ (Or.inr ⟨by omega, by omega⟩)).1
      (hlay _ (Or.inr ⟨by omega, by omega⟩)).2
  · rfl
end ccall
end Headline.PForm
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section sat
open Headline.Access
theorem qi_hi (bP SpP sbP : ℕ) (md : Md) (Q : Regs w 1021 → Prop)
    (hQ : ∀ r r', HiEq r r' → Q r → Q r') : QI bP SpP sbP md Q := by
  intro rh mh rP mP r m hJ hq
  cases md with
  | win e =>
    refine hQ r _ (fun i hi => ?_) hq
    rw [hJ.1 i hi]; simp only [inst, instR]; rw [dif_neg (by omega)]
  | spl => exact hQ r _ hJ.1 hq
theorem disp_hiEq {r r' : Regs w 1021} (h : HiEq r r') : Disp r r' :=
  ⟨h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide), h _ (by decide)⟩
end sat
section skip
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021}
  {O : Oracle w}
theorem jr_skip (md : Md) (u : Regs w 1021 → Regs w 1021) (hu : ∀ r r', HiEq r r' → HiEq (u r) (u r'))
    (hlo : ∀ r (i : Fin (1021 + 3)), i.val < 963 → u r i = r i)
    {rh : Regs w 1021} {mh : Mem w} {rP : Regs w 960} {mP : Mem w} {r : Regs w 1021} {m : Mem w}
    (hJ : JR bP SpP sbP md rh mh rP mP r m) : JR bP SpP sbP md (u rh) mh rP mP (u r) m := by
  cases md with
  | win e =>
    exact ⟨hu _ _ hJ.1, fun i h1 h2 => by rw [hlo _ i (by omega), hlo _ i (by omega)]; exact hJ.2.1 i h1 h2,
      fun i h => by rw [hlo _ i h.2]; exact hJ.2.2.1 i h, hJ.2.2.2⟩
  | spl => exact ⟨hu _ _ hJ.1, hJ.2⟩
end skip
section mid
open Headline.Access Headline.CCall
theorem ne_hi (i j : Fin (1021 + 3)) (hi : i.val < 963) (hj : 963 ≤ j.val) : i ≠ j :=
  fun e => by subst e; omega
theorem hi_reads {r r' : Regs w 1021} (h : HiEq r r') :
    phOf r = phOf r' ∧ lxOf r = lxOf r' ∧ lvOf r = lvOf r' ∧ (Ok 0 r ↔ Ok 0 r') ∧
      ∀ c, (Ok c r → Ok c r') := by
  have d := disp_hiEq h
  refine ⟨d.ph, by unfold lxOf; rw [h lxR (by decide)], d.lv, ?_, fun c hc => ⟨fun hd => hc.1 (d.dead.2 hd),
    d.ctr.symm.trans hc.2⟩⟩
  exact ⟨fun hc => ⟨fun hd => hc.1 (d.dead.2 hd), d.ctr.symm.trans hc.2⟩,
    fun hc => ⟨fun hd => hc.1 (d.dead.1 hd), d.ctr.trans hc.2⟩⟩
end mid
end Headline.PForm
end
section
set_option autoImplicit false
namespace Headline.RSeg
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.CCall Headline.BCall Headline.Seg
variable {w : ℕ}
noncomputable def pcWG (O : Oracle w) (c : GCallS w 990) (tpre : Trace)
    (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (G : Cont w)
    (rL : Regs w 1021) (memL : Mem w) (f : ℕ) : PMF (Option (Regs w 1021 × Mem w × Trace)) :=
  (c.M.run O f (rd hC9 rL) (view c.base c.Sp memL)).bind fun
    | none => PMF.pure none
    | some (ri, mi, ti) =>
      if (∀ e ∈ ti, e.2 < c.Sp) ∧ gcnt rL + ti.length ≤ c.C then
        (G (post (gpost c rL ri ti.length) (merge c.base c.Sp memL mi)).1
          (post (gpost c rL ri ti.length) (merge c.base c.Sp memL mi)).2.1).map
          (Machine.appendOut (tpre ++ (relT c.base ti ++
            (post (gpost c rL ri ti.length) (merge c.base c.Sp memL mi)).2.2)))
      else PMF.pure none
theorem pcW_eq (N : Machine w 1021) (O : Oracle w) (c : GCallS w 990) (tpre : Trace)
    (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace) (F : ℕ) (rL : Regs w 1021)
    (memL : Mem w) (f : ℕ) : pcW N O c tpre post F rL memL f = pcWG O c tpre post (N.run O F) rL memL f :=
  rfl
section gen
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (P Q : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (kpre kpost f : ℕ)
  (pre : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
  (hpre : ∀ r m, P r → DetExec N O r m (pre r m).1 (pre r m).2.1 (pre r m).2.2 kpre)
  (hselL : ∀ r m, P r → sel (pre r m).1 = some c)
  (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
  (hpost : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ) (m' : Mem w),
    DetExec N O (gpost c (pre r m).1 ri k) m' (post (gpost c (pre r m).1 ri k) m').1
      (post (gpost c (pre r m).1 ri k) m').2.1 (post (gpost c (pre r m).1 ri k) m').2.2 kpost)
  (hQ : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ) (m' : Mem w), Q (post (gpost c (pre r m).1 ri k) m').1)
include hsel hdep hC hpre hselL hpost hQ in
noncomputable def PhS.pcall : PhS N O P Q where
  W G r m := pcWG O c (pre r m).2.2 post G (pre r m).1 (pre r m).2.1 f
  k := kpre + (f + 1 + kpost)
  mono G G' h r m hp := by
    refine leS_bind _ _ _ fun o => ?_
    rcases o with _ | ⟨ri, mi, ti⟩
    · exact leS_refl _
    · simp only
      split_ifs
      · exact leS_map _ _ (h _ _ (hQ r m hp ri ti.length _)) _
      · exact leS_refl _
  dom F r m hp := by
    have h := pcall_ge N sel hsel hdep O c hC F f kpre kpost r (pre r m).1 m (pre r m).2.1
      (pre r m).2.2 (hpre r m hp) (hselL r m hp) post (hpost r m hp)
    rw [pcW_eq] at h
    rw [show kpre + (f + 1 + kpost) + F = kpre + (f + 1 + (kpost + F)) by omega]
    exact h
end gen
section inst
variable (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (P Q : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (hw : 990 < 2 ^ w)
  (sb f : ℕ) (nxt nxt2 : Regs w 1021 → Regs w 1021) (hx : ∀ r, P r → lxOf r = 0)
include hsel hdep hC hw hx in
noncomputable def PhS.ecall
    (hL : ∀ r m, P r → ∀ i ≤ 990,
      N.step (setLx (ldW sb r m i) i) = ldOp sb nxt (setLx (ldW sb r m i) i))
    (hselL : ∀ r m, P r → sel (nxt (setLx (ldW sb r m 990) 990)) = some c)
    (hQ : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ), Q (gpost c (nxt (setLx (ldW sb r m 990) 990)) ri k)) :
    PhS N O P Q :=
  PhS.pcall N sel hsel hdep O P Q c hC 991 0 f
    (fun r m => (nxt (setLx (ldW sb r m 990) 990), m, ldTr sb 990))
    (fun r m hp => by
      dsimp only
      have h := det_ld N O sb nxt hw r m (hL r m hp)
      rw [setLx_self r (hx r hp)] at h
      exact h)
    (fun r m hp => hselL r m hp) (fun r m => (r, m, [])) (fun _ _ _ _ _ _ => DetExec.refl _ _)
    (fun r m hp ri k _ => hQ r m hp ri k)
end inst
end Headline.RSeg
end
section
set_option autoImplicit false
namespace Headline.Rebuild
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call CombX.CallGe CombX.SubLaw Headline.Regmap Headline.GCall Headline.Dict Headline.DOp Headline.PExec Headline.DOpP Headline.CCall Headline.XLoop Headline.Flat Headline.Seg Headline.Access Headline.BCall Headline.RSeg
variable {w : ℕ}
section steps
variable (a : APar w) (p : RPar w) (r : Regs w 1021) (hd : ¬ IsDead r)
include hd
theorem step_rb (h : phOf r = 10 ∨ 12 ≤ phOf r) : (oramM (withR a p)).step r = rbStep a p r := by
  rw [step_nd _ r hd]
  have h0 : ¬ phOf r = 0 := by omega
  have h1 : ¬ phOf r = 1 := by omega
  have h2 : ¬ phOf r = 2 := by omega
  have h3 : ¬ phOf r = 3 := by omega
  have h4 : ¬ phOf r = 4 := by omega
  have h5 : ¬ phOf r = 5 := by omega
  have h6 : ¬ phOf r = 6 := by omega
  have h7 : ¬ phOf r = 7 := by omega
  have h8 : ¬ phOf r = 8 := by omega
  have h9 : ¬ phOf r = 9 := by omega
  have h11 : ¬ phOf r = 11 := by omega
  simp only [accStep, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h11, ite_false]
  rfl
theorem step_16 (h : phOf r = 16) : (oramM (withR a p)).step r = skipOp (xlU a p r) := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_17 (h : phOf r = 17) : (oramM (withR a p)).step r = ldOp (a.csb (lvOf r)) ldE r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_18 (h : phOf r = 18) :
    (oramM (withR a p)).step r = gcallOp hC9 (cExt a p (ctrOf r) (lvOf r)) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
theorem step_22 (h : phOf r = 22) :
    (oramM (withR a p)).step r = gcallOp hC9 (cBld a p (ctrOf r)) r := by
  rw [step_rb a p r hd (Or.inr (by omega))]
  simp (config := {decide := true}) only [rbStep, h, ite_true, ite_false]
end steps
def I16 (c j : ℕ) (r : Regs w 1021) : Prop := phOf r = 16 ∧ lxOf r = 0 ∧ lvOf r = j ∧ Ok c r
def P17 (c j : ℕ) (r : Regs w 1021) : Prop := phOf r = 17 ∧ lxOf r = 0 ∧ lvOf r = j ∧ Ok c r
noncomputable def selR (a : APar w) (p : RPar w) (r : Regs w 1021) : Option (GCallS w 990) :=
  if ¬ IsDead r ∧ phOf r = 18 then some (cExt a p (ctrOf r) (lvOf r))
  else if ¬ IsDead r ∧ phOf r = 22 then some (cBld a p (ctrOf r)) else none
theorem selR_spec (a : APar w) (p : RPar w) (r : Regs w 1021) (cc : GCallS w 990)
    (h : selR a p r = some cc) : (oramM (withR a p)).step r = gcallOp hC9 cc r := by
  unfold selR at h
  split_ifs at h with h1 h2
  · cases h; exact step_18 a p r h1.1 h1.2
  · cases h; exact step_22 a p r h2.1 h2.2
theorem selR_dep (a : APar w) (p : RPar w) (r r' : Regs w 1021) (h : HiEqG 990 r r') :
    selR a p r = selR a p r' := by
  have d := disp_of_hiEqG h
  simp only [selR, d.ph, d.ctr, d.lv, d.dead]
theorem z_of {k c : ℕ} (hk : k < 2 ^ w) (r : Regs w 1021) (h : Ok c r) : Z k c (setLx (setPh r k) 0) :=
  ⟨(disp_setLx _ 0).ph.trans (ph_set _ hk), lx_setLx' _, ok_of_disp (disp_setLx _ 0) (ok_setPh _ _ h)⟩
section seg
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w)
noncomputable def sGoX (c j : ℕ) (hj : j < a.L) (hx : p.xl c j = true) :
    PhS (oramM (withR a p)) O (I16 c j) (P17 c j) :=
  PhS.skip _ O _ _ (xlU a p) (fun r h => step_16 a p r h.2.2.2.1 h.1) (fun r h => by
    have e : xlU a p r = setPh r 17 := by
      simp only [xlU]; rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_pos hx]
    rw [e]
    exact ⟨ph_set _ (by omega), by rw [lx_setPh, h.2.1], by rw [lv_setPh, h.2.2.1],
      ok_setPh _ _ h.2.2.2⟩)
noncomputable def sSkX (c j : ℕ) (hj : j < a.L) (hx : p.xl c j = false) (hj' : j + 1 < 2 ^ w) :
    PhS (oramM (withR a p)) O (I16 c j) (I16 c (j + 1)) :=
  PhS.skip _ O _ _ (xlU a p) (fun r h => step_16 a p r h.2.2.2.1 h.1) (fun r h => by
    have e : xlU a p r = setLv r (j + 1) := by
      simp only [xlU]
      rw [if_pos (by rw [h.2.2.1]; exact hj), h.2.2.2.2, h.2.2.1, if_neg (by simp [hx])]
    rw [e]
    exact ⟨by rw [ph_setLv, h.1], by rw [lx_setLv, h.2.1], lv_set _ hj', ok_setLv _ _ h.2.2.2⟩)
include hw in
theorem ldE_props (c : ℕ) (x : Regs w 1021) (h : Ok c x) :
    phOf (ldE x) = 18 ∧ lvOf (ldE x) = lvOf x ∧ Ok c (ldE x) := by
  have hG := disp_setG (setPh (setIn x OblivHT.extractCmd) 18) 0
  have e : ldE x = setG (setPh (setIn x OblivHT.extractCmd) 18) 0 := rfl
  rw [e]
  exact ⟨hG.ph.trans (ph_set _ (by omega)), hG.lv.trans ((lv_setPh _ _).trans (disp_setIn x _).lv),
    ok_of_disp hG (ok_setPh _ _ (ok_of_disp (disp_setIn _ _) h))⟩
noncomputable def sExt (fE : ℕ → ℕ) (c j : ℕ) (hC : p.cCE j < 2 ^ w * 2 ^ w) (hj : j + 1 < 2 ^ w) :
    PhS (oramM (withR a p)) O (P17 c j) (I16 c (j + 1)) :=
  PhS.ecall (oramM (withR a p)) (selR a p) (selR_spec a p) (selR_dep a p) O (P17 c j) (I16 c (j + 1))
    (cExt a p c j) hC hw (a.csb j) (fE j) ldE (fun _ h => h.2.1)
    (fun r m h i hi => by
      have hD := disp_trans (disp_setLx (ldW (a.csb j) r m i) i) (disp_ldW (a.csb j) r m hi)
      rw [step_17 a p _ (fun hd => h.2.2.2.1 (hD.dead.1 hd)) (hD.ph.trans h.1), hD.lv, h.2.2.1])
    (fun r m h => by
      have hD : Disp (setLx (ldW (a.csb j) r m 990) 990) r :=
        disp_trans (disp_setLx _ 990) (disp_ldW _ r m le_rfl)
      obtain ⟨h18, hlv, hok⟩ := ldE_props hw c _ (ok_of_disp hD h.2.2.2)
      simp only [selR]; rw [if_pos ⟨hok.1, h18⟩, hok.2, hlv, hD.lv, h.2.2.1])
    (fun r m h ri k => by
      have hD : Disp (setLx (ldW (a.csb j) r m 990) 990) r :=
        disp_trans (disp_setLx _ 990) (disp_ldW _ r m le_rfl)
      obtain ⟨_, hlv, hok⟩ := ldE_props hw c _ (ok_of_disp hD h.2.2.2)
      set X := ldE (setLx (ldW (a.csb j) r m 990) 990)
      set Y := setG (ext X ri) (gcnt X + k)
      have hY : Disp Y X := disp_trans (disp_setG _ _) (disp_ext (le_refl 990) X ri)
      have hYl : lvOf Y = j := by rw [hY.lv, hlv, hD.lv, h.2.2.1]
      have e : gpost (cExt a p c j) X ri k = setLx (setLv (setPh Y 16) (lvOf Y + 1)) 0 := rfl
      rw [e]
      refine ⟨?_, lx_setLx' _, ?_, ?_⟩
      · rw [(disp_setLx _ 0).ph, ph_setLv, ph_set _ (by omega)]
      · rw [(disp_setLx _ 0).lv, lv_set _ (by rw [hYl]; exact hj), hYl]
      · exact ok_of_disp (disp_setLx _ 0) (ok_setLv _ _ (ok_setPh _ _ (ok_of_disp hY hok))))
variable (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
noncomputable def sLevX (c j : ℕ) : PhS (oramM (withR a p)) O (I16 c j) (I16 c (j + 1)) :=
  if hj : j < a.L then
    (if hx : p.xl c j = true then (sGoX a p O hw c j hj hx).comp (sExt a p O hw fE c j (hcCE j hj) (by omega))
    else sSkX a p O c j hj (by simpa using hx) (by omega))
  else PhS.bot _ O _ _
noncomputable def sXEnd (c : ℕ) : PhS (oramM (withR a p)) O (I16 c a.L) (Z 19 c) :=
  PhS.skip _ O _ _ (xlU a p) (fun r h => step_16 a p r h.2.2.2.1 h.1) (fun r h => by
    have e : xlU a p r = setLx (setPh r 19) 0 := by
      simp only [xlU]; rw [if_neg (by rw [h.2.2.1]; omega)]
    rw [e]; exact z_of (by omega) r h.2.2.2)
end seg
end Headline.Rebuild
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
def HiMap (u : Regs w 1021 → Regs w 1021) : Prop :=
  (∀ r r', PForm.HiEq r r' → PForm.HiEq (u r) (u r')) ∧ ∀ r (i : Fin (1021 + 3)), i.val < 963 → u r i = r i
theorem HiMap.comp {u v : Regs w 1021 → Regs w 1021} (hu : HiMap u) (hv : HiMap v) :
    HiMap fun r => u (v r) :=
  ⟨fun r r' h => hu.1 _ _ (hv.1 r r' h), fun r i hi => (hu.2 _ i hi).trans (hv.2 r i hi)⟩
theorem HiMap.upd (j : Fin (1021 + 3)) (hj : 963 ≤ j.val) (f : Regs w 1021 → Word w)
    (hf : ∀ r r', PForm.HiEq r r' → f r = f r') : HiMap fun r => Function.update r j (f r) :=
  ⟨fun r r' h i hi => by
    simp only [Function.update_apply]
    split_ifs
    · exact hf r r' h
    · exact h i hi,
   fun r i hi => Function.update_of_ne (ne_hi i j hi hj) _ _⟩
theorem hm_setPh (k : ℕ) : HiMap (w := w) fun r => CCall.setPh r k :=
  HiMap.upd _ (by decide) _ fun _ _ _ => rfl
theorem hm_setLx (k : ℕ) : HiMap (w := w) fun r => setLx r k :=
  HiMap.upd _ (by decide) _ fun _ _ _ => rfl
theorem hm_setLv (k : ℕ) : HiMap (w := w) fun r => Access.setLv r k :=
  HiMap.upd _ (by decide) _ fun _ _ _ => rfl
theorem hiR {r r' : Regs w 1021} (h : HiEq r r') (c : ℕ) :
    Access.phOf r = Access.phOf r' ∧ lxOf r = lxOf r' ∧ Access.lvOf r = Access.lvOf r' ∧
      pcOf r = pcOf r' ∧ mdOf r = mdOf r' ∧ (Access.Ok c r ↔ Access.Ok c r') ∧
      PerfORAM.EmbedR.idx r = PerfORAM.EmbedR.idx r' := by
  have hs : HiEq r' r := fun i hi => (h i hi).symm
  refine ⟨by unfold Access.phOf; rw [h _ (by decide)], by unfold lxOf; rw [h _ (by decide)],
    by unfold Access.lvOf; rw [h _ (by decide)], by unfold pcOf; rw [h _ (by decide)],
    by unfold mdOf; rw [h _ (by decide)], ⟨(hi_reads h).2.2.2.2 c, (hi_reads hs).2.2.2.2 c⟩, ?_⟩
  unfold PerfORAM.EmbedR.idx; rw [h _ (by decide), h _ (by decide)]
section rpf
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
theorem qi_Z (md : Md) (k c : ℕ) : QI a.baseP a.SpP a.sbP md (Z (w := w) k c) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, -, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e6.1 hq.2.2⟩
theorem qi_I16 (md : Md) (c j : ℕ) : QI a.baseP a.SpP a.sbP md (I16 (w := w) c j) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e6.1 hq.2.2.2⟩
theorem qi_P17 (md : Md) (c j : ℕ) : QI a.baseP a.SpP a.sbP md (P17 (w := w) c j) :=
  qi_hi _ _ _ _ _ fun r r' h hq => by
    obtain ⟨e1, e2, e3, -, -, e6, -⟩ := hiR h c
    exact ⟨e1 ▸ hq.1, e2 ▸ hq.2.1, e3 ▸ hq.2.2.1, e6.1 hq.2.2.2⟩
theorem hm_xlU : HiMap (w := w) (xlU a p) := by
  refine ⟨fun r r' h => ?_, fun r i hi => ?_⟩
  · obtain ⟨-, -, e3, -, -, -, -⟩ := hiR h 0
    have ec : ctrOf r = ctrOf r' := (disp_hiEq h).ctr
    simp only [xlU, e3, ec]
    split_ifs
    · exact (hm_setPh 17).1 _ _ h
    · exact (hm_setLv _).1 _ _ h
    · exact ((hm_setLx 0).comp (hm_setPh 19)).1 _ _ h
  · simp only [xlU]
    split_ifs
    · exact (hm_setPh 17).2 _ i hi
    · exact (hm_setLv _).2 _ i hi
    · exact ((hm_setLx 0).comp (hm_setPh 19)).2 _ i hi
end rpf
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
section circ
open PerfORAM.EmbedR
def PS (bP SpP sbP : ℕ) (a : ℕ) : Prop := (bP ≤ a ∧ a < bP + SpP) ∨ (sbP ≤ a ∧ a < sbP + 960)
end circ
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.Access Headline.Rebuild
variable {w : ℕ}
theorem ldE_hi (x x' : Regs w 1021) (h : ∀ i : Fin (1021 + 3), 3 ≤ i.val → x i = x' i) :
    ldE x = ldE x' := by
  simp only [ldE]; rw [setIn_R0 (K := 1021) h]
theorem merge_spl (bP SpP sbP : ℕ) (cb cS : ℕ)
    (hlay : ∀ x, cb ≤ x ∧ x < cb + cS → (x < bP ∨ bP + SpP ≤ x) ∧ (x < sbP ∨ sbP + 960 ≤ x))
    (rP : Regs w 960) (mh mP mi : Mem w) :
    merge cb cS (ovl sbP rP (merge bP SpP mh mP)) mi = ovl sbP rP (merge bP SpP (merge cb cS mh mi) mP) := by
  funext x
  by_cases hc : cb ≤ x ∧ x < cb + cS
  · have := hlay x hc
    simp only [ovl, merge]
    rw [if_pos hc, dif_neg (by omega), if_neg (by omega), if_pos hc]
  · simp only [ovl, merge]
    rw [if_neg hc]
    split_ifs <;> rfl
def Av (a : APar w) (x : ℕ) : Prop :=
  (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 990 ≤ x)
structure RLay (a : APar w) (p : RPar w) (c : ℕ) : Prop where
  xo : ∀ j < p.nX, Av a (p.xout + j)
  sr : ∀ j < p.nB c + 1, Av a (p.src + j)
  gA : ∀ g ∈ p.cA c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)
  gB : ∀ g ∈ p.cB c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)
  gC : ∀ g ∈ p.cC c, ∀ i, ¬ PS a.baseP a.SpP a.sbP (g.addr i)
  tj : ∀ x, ((a.csb (p.tj c) ≤ x ∧ x < a.csb (p.tj c) + 990) ∨
      (a.cbase (p.tj c) ≤ x ∧ x < a.cbase (p.tj c) + a.cSp (p.tj c))) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)
end Headline.PRun
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section defs
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  {N : Machine w 1021} {O : Oracle w}
abbrev PFormE {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) (mi mo : Md) (n : ℕ) (V : Type) (ν : PMF V)
    (prog : V → List (PIns (CS w) w)) : Prop :=
  (∀ v, cntQ (prog v) = n) ∧
    (∀ v y rP mP x' rP' mP' hs,
      some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog v) (none, y) rP mP).support → x'.1 = none) ∧
    (∀ rh mh rP mP r m t0 y, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
      ∀ v x' rP' mP' hs rh' mh' t',
        some (x', rP', mP', hs) ∈ (qexec MP O fP NP hNP (prog v) (some (rh, mh, t0), y) rP mP).support →
        x'.1 = some (rh', mh', t') → Q (inst bP SpP sbP mo rh' mh' rP' mP').1 ∧ HZ SpP mP') ∧
    ∀ G : Cont w, JIns bP SpP sbP mo Q G →
      ∀ rh mh rP mP r m t0 y, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
        (S.W G r m).map (appendOut t0) =
          ν.bind fun v => (qexec MP O fP NP hNP (prog v) (some (rh, mh, t0), y) rP mP).bind
            (kern bP SpP sbP mo G)
structure PFormD {P Q : Regs w 1021 → Prop} (S : PhS N O P Q) (mi mo : Md) (n : ℕ) : Type 1 where
  V : Type
  ν : PMF V
  prog : V → List (PIns (CS w) w)
  spec : PFormE bP SpP sbP MP fP NP hNP S mi mo n V ν prog
variable {bP SpP sbP MP fP NP hNP} in
theorem PFormD.toP {P Q : Regs w 1021 → Prop} {S : PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d : PFormD bP SpP sbP MP fP NP hNP S mi mo n) : PForm bP SpP sbP MP fP NP hNP S mi mo n :=
  ⟨d.V, d.ν, d.prog, d.spec⟩
variable {bP SpP sbP MP fP NP hNP} in
noncomputable def PFormD.ofEq {P Q : Regs w 1021 → Prop} {S S' : PhS N O P Q} {mi mo : Md}
    {n : ℕ} (e : S = S') (h : PFormD bP SpP sbP MP fP NP hNP S' mi mo n) :
    PFormD bP SpP sbP MP fP NP hNP S mi mo n :=
  ⟨h.V, h.ν, h.prog, by subst e; exact h.spec⟩
variable {bP SpP sbP MP fP NP hNP} in
noncomputable def PFormD.dite {P Q : Regs w 1021 → Prop} {c : Prop} {_ : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo n)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo n) :
    PFormD bP SpP sbP MP fP NP hNP (dite c S1 S2) mi mo n :=
  if h : c then PFormD.ofEq (dif_pos h) (d1 h)
  else PFormD.ofEq (dif_neg h) (d2 h)
end defs
section form
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  {N : Machine w 1021} {O : Oracle w}
noncomputable def PFormD.comp {P Q R : Regs w 1021 → Prop} {s1 : PhS N O P Q} {s2 : PhS N O Q R}
    {m1 m2 m3 : Md} {n1 n2 : ℕ} (h1 : PFormD bP SpP sbP MP fP NP hNP s1 m1 m2 n1)
    (h2 : PFormD bP SpP sbP MP fP NP hNP s2 m2 m3 n2) (hQ : QI bP SpP sbP m2 Q) :
    PFormD bP SpP sbP MP fP NP hNP (s1.comp s2) m1 m3 (n1 + n2) := by
  refine ⟨h1.V × h2.V, h1.ν.bind fun a => h2.ν.map fun b => (a, b), fun v => h1.prog v.1 ++ h2.prog v.2, ?_⟩
  have hj := PForm.jins bP SpP sbP MP fP NP hNP h2.toP hQ
  obtain ⟨V1, ν1, p1, c1, d1, u1, w1⟩ := h1
  obtain ⟨V2, ν2, p2, c2, d2, u2, w2⟩ := h2
  dsimp only
  refine ⟨fun v => by rw [cntQ_append, c1, c2], ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    obtain ⟨x1, rP1, mP1, hh1, hx1, hh2, hx2⟩ := supp_append MP fP NP hNP _ _ _ _ _ _ _ _ _ h
    have e := d1 v.1 y rP mP x1 rP1 mP1 hh1 hx1
    obtain ⟨x1a, x1b⟩ := x1
    simp only at e; subst e
    exact d2 v.2 x1b rP1 mP1 x' rP' mP' hh2 hx2
  · intro rh mh rP mP r m t0 y hr hJ hz v x' rP' mP' hs rh' mh' t' h hx'
    obtain ⟨x1, rP1, mP1, hh1, hx1, hh2, hx2⟩ := supp_append MP fP NP hNP _ _ _ _ _ _ _ _ _ h
    obtain ⟨x1a, x1b⟩ := x1
    rcases x1a with _ | ⟨rh1, mh1, t1⟩
    · have := d2 v.2 x1b rP1 mP1 x' rP' mP' hh2 hx2; rw [hx'] at this; cases this
    · obtain ⟨q1, z1⟩ := u1 rh mh rP mP r m t0 y hr hJ hz v.1 _ rP1 mP1 hh1 rh1 mh1 t1 hx1 rfl
      exact u2 rh1 mh1 rP1 mP1 _ _ t1 x1b q1 (jr_inst bP SpP sbP m2 rh1 mh1 rP1 mP1) z1 v.2 x' rP' mP'
        hh2 rh' mh' t' hx2 hx'
  · intro G hG rh mh rP mP r m t0 y hr hJ hz
    show (s1.W (s2.W G) r m).map (appendOut t0) = _
    rw [w1 (s2.W G) (hj G hG) rh mh rP mP r m t0 y hr hJ hz, PMF.bind_bind]
    congr 1; funext a
    rw [PMF.bind_map]
    simp only [Function.comp_def, qexec_append, PMF.bind_bind]
    rw [PMF.bind_comm]
    refine bind_congr_supp' _ _ _ fun o ho => ?_
    rcases o with _ | ⟨⟨x1a, x1b⟩, rP1, mP1, hh1⟩
    · simp only [kern, qk, PMF.pure_bind]; rw [PMF.bind_const]
    rcases x1a with _ | ⟨rh1, mh1, t1⟩
    · simp only [kern]
      symm
      refine bind_const_supp _ _ _ fun b _ => ?_
      simp only [qk]
      exact kern_dead bP SpP sbP MP fP NP hNP m3 G (p2 b) x1b rP1 mP1 (d2 b x1b rP1 mP1) _
        (fun o => by rcases o with _ | ⟨_, _, _, _⟩ <;> rfl)
    · obtain ⟨q1, z1⟩ := u1 rh mh rP mP r m t0 y hr hJ hz a _ rP1 mP1 hh1 rh1 mh1 t1 ho rfl
      simp only [kern]
      rw [w2 G hG rh1 mh1 rP1 mP1 _ _ t1 x1b q1 (jr_inst bP SpP sbP m2 rh1 mh1 rP1 mP1) z1]
      congr 1; funext b
      simp only [qk, PMF.bind_map]
      congr 1; funext o2
      rcases o2 with _ | ⟨⟨_ | ⟨_, _, _⟩, _⟩, _, _, _⟩ <;> rfl
noncomputable def PFormD.det {P Q : Regs w 1021 → Prop} (mi mo : Md) (k : ℕ)
    (d : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
    (hd : ∀ r m, P r → DetExec N O r m (d r m).1 (d r m).2.1 (d r m).2.2 k)
    (hQ : ∀ r m, P r → Q (d r m).1) (hQI : QI bP SpP sbP mo Q)
    (hJ : ∀ rh mh rP mP r m, P r → JR bP SpP sbP mi rh mh rP mP r m → HZ SpP mP →
      JR bP SpP sbP mo (d rh mh).1 (d rh mh).2.1 rP mP (d r m).1 (d r m).2.1 ∧
        (d r m).2.2 = (d rh mh).2.2) :
    PFormD bP SpP sbP MP fP NP hNP (PhS.det N O P Q k d hd hQ) mi mo 0 := by
  refine ⟨Unit, PMF.pure (), fun _ => [PIns.up (detU d)], fun _ => rfl, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; rfl
  · intro rh mh rP mP r m t0 y hr hJr hz v x' rP' mP' hs rh' mh' t' h hx
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, h3, -⟩ := h
    subst rP' mP'
    simp only [detU, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, -⟩ := hx
    exact ⟨hQI _ _ _ _ _ _ (hJ rh mh rP mP r m hr hJr hz).1 (hQ r m hr), hz⟩
  · intro G hG rh mh rP mP r m t0 y hr hJr hz
    obtain ⟨j1, j2⟩ := hJ rh mh rP mP r m hr hJr hz
    show ((G (d r m).1 (d r m).2.1).map (appendOut (d r m).2.2)).map (appendOut t0) = _
    rw [PMF.pure_bind, qexec_up1, PMF.pure_bind,
      hG _ _ _ _ _ _ (hQ r m hr) j1 hz, PMF.map_comp, appendOut_appendOut, j2]
    rfl
noncomputable def PFormD.bot {P Q : Regs w 1021 → Prop} (mi mo : Md) :
    PFormD bP SpP sbP MP fP NP hNP (Access.PhS.bot N O P Q) mi mo 0 := by
  refine ⟨Unit, PMF.pure (), fun _ => [PIns.up fun x => (none, x.2)], fun _ => rfl, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]
  · intro rh mh rP mP r m t0 y hr hJr hz v x' rP' mP' hs rh' mh' t' h hx
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1] at hx; cases hx
  · intro G hG rh mh rP mP r m t0 y hr hJr hz
    show (PMF.pure none).map (appendOut t0) = _
    rw [PMF.pure_map, PMF.pure_bind, qexec_up1, PMF.pure_bind]
    rfl
variable (hdis : bP + SpP ≤ sbP ∨ sbP + 990 ≤ bP)
include hdis
variable (C : ℕ) (p : List (LIns (DS w) w)) (InD : Regs w 1021 → Prop)
  (hInD : ∀ r r', Stab r r' → InD r' → InD r)
  (hst : ∀ r, InD r → (pcOf r < p.length ∨ mdOf r = 1) → N.step r = dopOp MP bP SpP C NP hNP p r)
  (hw : 1 ≤ w) (hlen : p.length < 2 ^ w) (hC : C < 2 ^ w * 2 ^ w)
  (hI : ∀ s : DS w, Bd (2 ^ w - 1) s → AllSt (Bd (2 ^ w - 1)) (Bd (2 ^ w - 1)) p s)
noncomputable def PFormD.dop (e : ℕ)
    (hQI : QI bP SpP sbP (.win 0) (fun r => InD r ∧ pcOf r = p.length ∧ mdOf r = 0)) :
    PFormD bP SpP sbP MP fP NP hNP (PhS.dop N O fP MP bP SpP C NP hNP p InD hInD hst hw hlen hC hI)
      (.win e) (.win 0) (Dict.cnt p) := by
  refine ⟨Unit, PMF.pure (), fun _ => dopProg bP SpP p C, fun _ => cntQ_dopProg bP SpP p C, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    rw [qexec_dopProg, PMF.mem_support_bind_iff] at h
    obtain ⟨o, -, h⟩ := h
    rcases o with _ | ⟨rP1, mP1, hs1⟩
    · simp at h
    · simp only [PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1]; rfl
  · intro rh mh rP mP r m t0 y hr hJ hz v x' rP' mP' hs rh' mh' t' h hx
    rw [qexec_dopProg, PMF.mem_support_bind_iff] at h
    obtain ⟨o, ho, h⟩ := h
    rcases o with _ | ⟨rP1, mP1, hs1⟩
    · simp at h
    · simp only [PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, h2, h3, -⟩ := h
      subst rP' mP'
      simp only [startU, Option.map_some, Option.getD_some] at ho
      simp only [finD] at hx
      split_ifs at hx with hg
      · simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, -⟩ := hx
        exact ⟨hQI _ _ _ _ _ _ (jr_dop bP SpP sbP p hs1 rP1 mP1 hJ.1 hJ.2.2.2)
          (q_dop p InD hInD hlen r hr hs1 rP1), hz_dop SpP MP fP NP hNP p C _ _ _ mP rP1 mP1 hs1 ho hg hz⟩
  · intro G hG rh mh rP mP r m t0 y hr hJ hz
    rw [PMF.pure_bind, rhs_dop]
    show ((pexec MP O fP NP hNP p (getDS r) (rd hP r) (view bP SpP m)).bind
      (dkG bP SpP C G p r m)).map (appendOut t0) = _
    rw [view_jr bP SpP sbP hdis hJ hz, getDS_hi hJ.1, PMF.map_bind]
    refine Eq.trans (bind_congr_supp' _ _ (dK bP SpP G p C rh mh t0) fun o ho => ?_)
      (pexec_congr0 MP fP NP hNP _ (fun r1 r2 m h hR => ?_) p _ _ _ _ (rd_jr bP SpP sbP hJ))
    · rcases o with _ | ⟨rP', mP', hs⟩
      · simp only [dkG, dK, PMF.pure_map]; rfl
      · simp only [dkG, dK, gcnt_hi hJ.1]
        split_ifs with hg
        · rw [hG _ _ _ _ _ _ (q_dop p InD hInD hlen r hr hs rP') (jr_dop bP SpP sbP p hs rP' mP' hJ.1
            hJ.2.2.2) (hz_dop SpP MP fP NP hNP p C _ _ _ mP rP' mP' hs ho hg hz),
            PMF.map_comp, appendOut_appendOut]
          rfl
        · exact PMF.pure_map _ _
    · simp only [dK]; rw [instR_R0 _ hR]
end form
end Headline.PForm
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ}
section skip
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP) {N : Machine w 1021}
  {O : Oracle w}
noncomputable def PFormD.skip {P Q : Regs w 1021 → Prop} (md : Md) (u : Regs w 1021 → Regs w 1021)
    (hst : ∀ r, P r → N.step r = Access.skipOp (u r)) (hQ : ∀ r, P r → Q (u r))
    (hQI : QI bP SpP sbP md Q) (hu : ∀ r r', HiEq r r' → HiEq (u r) (u r'))
    (hlo : ∀ r (i : Fin (1021 + 3)), i.val < 963 → u r i = r i) :
    PFormD bP SpP sbP MP fP NP hNP (Access.PhS.skip N O P Q u hst hQ) md md 0 :=
  PFormD.det bP SpP sbP MP fP NP hNP md md 1 _ _ _ hQI fun _ _ _ _ _ _ _ hJ _ =>
    ⟨jr_skip bP SpP sbP md u hu hlo hJ, rfl⟩
noncomputable def PFormD.idS {P : Regs w 1021 → Prop} (md : Md) (hQI : QI bP SpP sbP md P) :
    PFormD bP SpP sbP MP fP NP hNP (PhS.idS (N := N) (O := O) P) md md 0 := by
  refine ⟨Unit, PMF.pure (), fun _ => [], fun _ => rfl, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    simp only [qexec, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]
  · intro rh mh rP mP r m t0 y hr hJ hz v x' rP' mP' hs rh' mh' t' h hx
    simp only [qexec, PMF.support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, h3, -⟩ := h
    subst rP' mP'
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, -⟩ := hx
    exact ⟨hQI _ _ _ _ _ _ hJ hr, hz⟩
  · intro G hG rh mh rP mP r m t0 y hr hJ hz
    show (G r m).map (appendOut t0) = _
    rw [hG _ _ _ _ _ _ hr hJ hz, PMF.pure_bind]
    simp only [qexec, PMF.pure_bind]
    rfl
noncomputable def PFormD.chain (I : ℕ → Regs w 1021 → Prop) (s : ∀ j, PhS N O (I j) (I (j + 1))) (md : Md)
    (hI : ∀ j, QI bP SpP sbP md (I j)) (h : ∀ j, PFormD bP SpP sbP MP fP NP hNP (s j) md md 0) :
    ∀ n, PFormD bP SpP sbP MP fP NP hNP (PhS.chain I s n) md md 0
  | 0 => PFormD.idS bP SpP sbP MP fP NP hNP md (hI 0)
  | n + 1 => PFormD.comp bP SpP sbP MP fP NP hNP (PFormD.chain I s md hI h n) (h n) (hI n)
end skip
end Headline.PForm
end
section
set_option autoImplicit false
namespace Headline.DView
open OblivRAM OblivRAMLib OblivRAMLib.Machine OblivHT OblivHT2 CombX.Wrap CombX.CallGe Headline.Regmap Headline.GCall Headline.Dict Headline.CCall Headline.Seg Headline.Access Headline.DOp Headline.DOpP
def HD (i : Fin (1021 + 3)) : Prop := 1000 ≤ i.val ∧ i.val ≤ 1007
end Headline.DView
end
section
set_option autoImplicit false
namespace Headline.Contr
open OblivRAM OblivRAMLib OblivHT OblivHT2 CombX.Call Headline.Dict Headline.Access Headline.Rebuild Headline.DView
variable {w : ℕ}
structure BSpec (U : Ent w → Prop) (B : List (Ent w)) : Prop where
  sorted : Dict.Sorted B
  memb : ∀ e, key e < 2 ^ w - 1 → (e ∈ B ↔ U e)
  first : ∀ k e, B.find? (fk k) = some e → k < 2 ^ w - 1 →
    ∀ e', U e' → key e' = k → (e 1).val ≤ (e' 1).val
structure Sched (a : APar w) (p : RPar w) : Prop where
  hL : 8 * a.L ≤ 2 ^ w
  tj_lt : ∀ c, a.due c = true → p.tj c < a.L
  full_reb : ∀ c, a.due c = true → ∀ i, a.full c i =
    ((a.full (c - 1) i && !(p.xl c i) && decide (i ≠ p.tj c)) || decide (i = p.tj c))
  full_acc : ∀ c, a.due (c + 1) = false → a.full (c + 1) = a.full c
  xl_full : ∀ c i, a.due c = true → p.xl c i = true → a.full (c - 1) i = true
noncomputable def nwFind (k : Word w) : List (Σ n, Fin n → Elem w) → Option (Word w)
  | [] => none
  | A :: As => (findKey A.2 k).or (nwFind k As)
noncomputable def bSrcs (a : APar w) (p : RPar w) (nT : ℕ → ℕ) (d1 : ℕ) (n1 : ℕ → ℕ) (c : ℕ)
    (m : Mem w) : List (Σ n, Fin n → Elem w) :=
  ⟨n1 c, readArrAt d1 (n1 c) m⟩ :: ((List.range a.L).filter (fun i => p.xl c i)).map
    fun i => ⟨nT i, readArr (nT i) (view (a.cbase i) (a.cSp i) m)⟩
def SrcOk (As : List (Σ n, Fin n → Elem w)) (cap : ℕ) : Prop :=
  (∀ A ∈ As, DistinctKeys A.2) ∧
    As.Pairwise (fun A B => ∀ i j (k v v' : Word w), A.2 i = some (k, v) → B.2 j = some (k, v') → False) ∧
    (As.map fun A => (Finset.univ.filter fun i => (A.2 i).isSome).card).sum ≤ cap
def hdFr (V : List (Ent w)) (k : ℕ) : Bool :=
  ((V.find? (fk k)).map fun h => decide (tagSt (h 1) = 0)) == some true
def mkSt (V : List (Ent w)) (e : Ent w) : Ent w := if hdFr V (key e) = true then stampE e else e
structure RCon (a : APar w) (p : RPar w) (m₁ m₂ : ℕ) where
  nT : ℕ → ℕ
  lvD : ℕ
  cD : ℕ → ℕ
  xB : ℕ
  nEo : ℕ → ℕ
  nE : ℕ → ℕ
  hnB : ∀ c, p.nB c = 3 * nE c
  d1 : ℕ
  n1 : ℕ → ℕ
  d2 : ℕ
  n2 : ℕ → ℕ
  hn2 : ∀ c, a.L * (m₁ + m₂) ≤ n2 c
  cA_D2 : ∀ c (t : OblivCircuit.Circuit.Tape (p.cA c)) (m : Mem w),
    (arr m (p.xout + xB) (nEo c)).countP (kpS p c) ≤ n2 c →
    (∀ e ∈ arr m (p.xout + xB) (nEo c), realE e = true → (e 1).val < 8 * a.L) →
    ((arr (OblivCircuit.Circuit.run (p.cA c) t m) d2 (n2 c)).filter realE).Perm
      (((arr m (p.xout + xB) (nEo c)).filter (kpS p c)).map
        (mkSt (dview (fun b => m (p.xout + b - p.xa0)) lvD (cD c) (p.xa0 + xB) (nEo c))))
  cA_D1 : ∀ c (t : OblivCircuit.Circuit.Tape (p.cA c)) (m : Mem w),
    DistinctKeys (readArrAt d1 (n1 c) (OblivCircuit.Circuit.run (p.cA c) t m)) ∧
    ∀ k : Word w, k.val < 2 ^ w - 1 →
      findKey (readArrAt d1 (n1 c) (OblivCircuit.Circuit.run (p.cA c) t m)) k =
        ((dview (fun b => m (p.xout + b - p.xa0)) lvD (cD c) (p.xa0 + xB) (nEo c)).find? (fk k.val)).bind
          fun e => if drpS p c e = true then none else some (e 2)
  cB_load : ∀ c (t : OblivCircuit.Circuit.Tape (p.cB c)) (m : Mem w),
    SrcOk (bSrcs a p nT d1 n1 c m) (nT (p.tj c)) →
    ∃ I : Fin (nT (p.tj c)) → Elem w,
      view (a.cbase (p.tj c)) (a.cSp (p.tj c)) (OblivCircuit.Circuit.run (p.cB c) t m) = loadArr I ∧
      DistinctKeys I ∧ ∀ k : Word w, k.val < 2 ^ w - 1 → findKey I k = nwFind k (bSrcs a p nT d1 n1 c m)
  cC_B : ∀ c (t : OblivCircuit.Circuit.Tape (p.cC c)) (m : Mem w),
    BSpec (fun e => e ∈ arr m d2 (n2 c) ∨ e ∈ lvE (p.tj c)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c)) m₁ m)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c) + 3 * m₁) m₂ m))
      (arr (OblivCircuit.Circuit.run (p.cC c) t m) p.src (nE c))
  cC_perm : ∀ c (t : OblivCircuit.Circuit.Tape (p.cC c)) (m : Mem w),
    ((arr (OblivCircuit.Circuit.run (p.cC c) t m) p.src (nE c)).filter realE).Perm
      ((arr m d2 (n2 c)).filter realE ++ (lvE (p.tj c)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c)) m₁ m)
        (readArrAt (a.cbase (p.tj c) + 3 * nT (p.tj c) + 3 * m₁) m₂ m)).filter realE)
section reb
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (hS : Sched a p) (R : RCon a p m₁ m₂)
  (St : ℕ → (Fin m₁ → Elem w) × (Fin m₂ → Elem w))
noncomputable def vImg (c : ℕ) (mx : Mem w) : List (Ent w) :=
  dview (fun b => mx (p.xout + b - p.xa0)) R.lvD (R.cD c) (p.xa0 + R.xB) (R.nEo c)
end reb
end Headline.Contr
end
section
set_option autoImplicit false
namespace Headline.HSched
open Headline.Access Headline.Rebuild Headline.GRun
section counter
variable (P0 K : ℕ)
variable {P0}
theorem div_pred (hP : 0 < P0) {c : ℕ} (h : due P0 c = true) : (c - 1) / P0 + 1 = c / P0 := by
  simp only [due, decide_eq_true_eq] at h
  obtain ⟨hc, hm⟩ := h
  obtain ⟨q, rfl⟩ : P0 ∣ c := Nat.dvd_of_mod_eq_zero hm
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0; simp at hc
    · exact h0
  rw [Nat.mul_div_cancel_left q hP]
  have e : P0 * q - 1 = P0 * (q - 1) + (P0 - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]; omega
  rw [e, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega)]; omega
end counter
end Headline.HSched
end
section
set_option autoImplicit false
namespace Headline.Lazy
open OblivRAM OblivHT OblivHT2 OblivRAMLib
open scoped ENNReal
variable {w K n : ℕ}
def TapeForm {A B : Type} (f : A → PMF B) : Prop :=
  ∃ (V : Type) (ν : PMF V) (g : A → V → B), ∀ a, f a = ν.map (g a)
theorem TapeForm.run (M : Machine w K) (O : Oracle w) (f : ℕ) :
    TapeForm fun x : Regs w K × Mem w => M.run O f x.1 x.2 :=
  ⟨Fin f → Tape.Coin M, PMF.uniformOfFintype _, fun x t => Tape.detRun M O f t x.1 x.2,
    fun x => Tape.run_tape M O f x.1 x.2⟩
end Headline.Lazy
end
section
set_option autoImplicit false
namespace PerfORAM.Abs
open OblivRAM
section defs
variable (D K : ℕ)
def fullB (t : ℕ) (top : Bool) (k : ℕ) : Bool :=
  decide (1 ≤ k) && (if k < K then decide (2 ^ (k - 1) ≤ t % 2 ^ k) else (decide (k = K) && top))
end defs
structure St (w N D K : ℕ) where
  t : ℕ
  top : Bool
  dat : Fin N → Word w
  loc : ℕ → ℕ
  ids : ℕ → List ℕ
  R : Finset (Fin (K + 1) × ℕ × ℕ)
variable {w N D K : ℕ}
def full (s : St w N D K) (k : ℕ) : Prop := fullB K s.t s.top k = true
end PerfORAM.Abs
end
section
set_option autoImplicit false
set_option linter.dupNamespace false
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section rpf
open Headline.Access Headline.Rebuild
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
noncomputable def pfD_sXEnd (c : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sXEnd a p O hw c) .spl .spl 0 :=
  PFormD.skip _ _ _ _ _ _ _ .spl (xlU a p) _ _ (qi_Z a _ 19 c) (hm_xlU a p).1 (hm_xlU a p).2
noncomputable def pfD_sGoX (c j : ℕ) (hj : j < a.L) (hx : p.xl c j = true) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sGoX a p O hw c j hj hx) .spl .spl 0 :=
  PFormD.skip _ _ _ _ _ _ _ .spl (xlU a p) _ _ (qi_P17 a _ c j) (hm_xlU a p).1 (hm_xlU a p).2
noncomputable def pfD_sSkX (c j : ℕ) (hj : j < a.L) (hx : p.xl c j = false) (hj' : j + 1 < 2 ^ w) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sSkX a p O c j hj hx hj') .spl .spl 0 :=
  PFormD.skip _ _ _ _ _ _ _ .spl (xlU a p) _ _ (qi_I16 a _ c (j + 1)) (hm_xlU a p).1 (hm_xlU a p).2
end rpf
end Headline.PRun
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall
variable {w : ℕ}
section pcall
variable (bP SpP sbP : ℕ) (MP : Machine w 960) (fP NP : ℕ) (hNP : 0 < NP)
  (N : Machine w 1021) (sel : Regs w 1021 → Option (GCallS w 990))
  (hsel : ∀ r c, sel r = some c → N.step r = gcallOp hC9 c r)
  (hdep : ∀ r r', HiEqG 990 r r' → sel r = sel r') (O : Oracle w)
  (P Q : Regs w 1021 → Prop) (c : GCallS w 990) (hC : c.C < 2 ^ w * 2 ^ w) (kpre kpost f : ℕ)
  (pre : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
  (hpre : ∀ r m, P r → DetExec N O r m (pre r m).1 (pre r m).2.1 (pre r m).2.2 kpre)
  (hselL : ∀ r m, P r → sel (pre r m).1 = some c)
  (post : Regs w 1021 → Mem w → Regs w 1021 × Mem w × Trace)
  (hpost : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ) (m' : Mem w),
    DetExec N O (gpost c (pre r m).1 ri k) m' (post (gpost c (pre r m).1 ri k) m').1
      (post (gpost c (pre r m).1 ri k) m').2.1 (post (gpost c (pre r m).1 ri k) m').2.2 kpost)
  (hQ : ∀ r m, P r → ∀ (ri : Regs w 990) (k : ℕ) (m' : Mem w), Q (post (gpost c (pre r m).1 ri k) m').1)
noncomputable def PFormD.pcall
    (hpreJ : ∀ rh mh rP mP r m, P r → JR bP SpP sbP .spl rh mh rP mP r m →
      (pre r m).1 = (pre rh mh).1 ∧ (pre r m).2.2 = (pre rh mh).2.2 ∧
        (pre r m).2.1 = ovl sbP rP (merge bP SpP (pre rh mh).2.1 mP))
    (hview : ∀ (rP : Regs w 960) (mh mP : Mem w),
      view c.base c.Sp (ovl sbP rP (merge bP SpP mh mP)) = view c.base c.Sp mh)
    (hpostJ : ∀ (X : Regs w 1021) (mh : Mem w) (rP : Regs w 960) (mP mi : Mem w),
      post X (merge c.base c.Sp (ovl sbP rP (merge bP SpP mh mP)) mi) =
        ((post X (merge c.base c.Sp mh mi)).1,
          ovl sbP rP (merge bP SpP (post X (merge c.base c.Sp mh mi)).2.1 mP),
          (post X (merge c.base c.Sp mh mi)).2.2)) :
    PFormD bP SpP sbP MP fP NP hNP
      (PhS.pcall N sel hsel hdep O P Q c hC kpre kpost f pre hpre hselL post hpost hQ) .spl .spl 0 := by
  refine ⟨Fin f → Tape.Coin c.M, PMF.uniformOfFintype _,
    fun t => [PIns.up (pcU O c f pre post t)], fun _ => rfl, ?_, ?_, ?_⟩
  · intro v y rP mP x' rP' mP' hs h
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [h.1]; rfl
  · intro rh mh rP mP r m t0 y hr hJ hz v x' rP' mP' hs rh' mh' t' h hx'
    rw [qexec_up1, PMF.support_pure, Set.mem_singleton_iff] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, h2, h3, -⟩ := h
    subst rP' mP'
    refine ⟨?_, hz⟩
    simp only [pcU, Option.bind_some] at hx'
    unfold pcD at hx'
    split at hx'
    · simp at hx'
    · rename_i ri mi ti _
      split_ifs at hx' with hg
      swap
      · simp at hx'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx'
      obtain ⟨rfl, -, -⟩ := hx'
      show Q (post _ _).1
      have hq := hQ r m hr ri ti.length (merge c.base c.Sp (pre rh mh).2.1 mi)
      rw [(hpreJ rh mh rP mP r m hr hJ).1] at hq
      exact hq
  · intro G hG rh mh rP mP r m t0 y hr hJ hz
    obtain ⟨e1, e2, e3⟩ := hpreJ rh mh rP mP r m hr hJ
    show (pcWG O c (pre r m).2.2 post G (pre r m).1 (pre r m).2.1 f).map (appendOut t0) = _
    rw [e1, e2, e3]
    unfold pcWG
    rw [Tape.run_tape, hview, PMF.bind_map, PMF.map_bind]
    congr 1; funext t
    rw [qexec_up1, PMF.pure_bind]
    simp only [Function.comp, pcU, Option.bind_some]
    unfold pcD
    split
    · rename_i hd
      rw [hd]; simp only [Option.map_none]; exact PMF.pure_map _ _
    · rename_i ri mi ti hd
      rw [hd]
      dsimp only
      split_ifs with hg
      · simp only [Option.map_some, kern, inst]
        rw [hpostJ, PMF.map_comp, appendOut_appendOut]
      · exact PMF.pure_map _ _
end pcall
end Headline.PRun
namespace Headline.PRun
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.Access Headline.Rebuild
variable {w : ℕ}
section rpf
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hdis : a.baseP + a.SpP ≤ a.sbP ∨ a.sbP + 990 ≤ a.baseP)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
noncomputable def pfD_sExt (fE : ℕ → ℕ) (c j : ℕ) (hC : p.cCE j < 2 ^ w * 2 ^ w) (hj : j + 1 < 2 ^ w)
    (hl : ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
      (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sExt a p O hw fE c j hC hj) .spl .spl 0 := by
  delta sExt PhS.ecall
  refine PFormD.pcall a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP _ _ _ _ O _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun rh mh rP mP r m _ hJ => ⟨rL_spl a.baseP a.SpP a.sbP (cExt a p c j) (a.csb j) ldE hl ldE_hi hJ.1
      hJ.2, rfl, hJ.2⟩)
    (fun rP mh mP => view_spl a.baseP a.SpP a.sbP (cExt a p c j) (a.csb j) hl rfl)
    (fun X mh rP mP mi => ?_)
  exact Prod.ext rfl (Prod.ext (merge_spl a.baseP a.SpP a.sbP (a.cbase j) (a.cSp j)
    (fun x hx => hl x (Or.inr hx)) rP mh mP mi) rfl)
include hlay in
noncomputable def pfD_sLevX (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c j : ℕ) :
    PFormD a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (sLevX a p O hw fE hLw hcCE c j) .spl .spl 0 := by
  delta sLevX
  exact PFormD.dite
    (fun hj => PFormD.dite
      (fun hx => PFormD.comp _ _ _ _ _ _ _ (pfD_sGoX a p O hw fP c j hj hx)
        (pfD_sExt a p O hw fP fE c j (hcCE j hj) (by omega) (hlay j hj)) (qi_P17 a _ c j))
      (fun hx => pfD_sSkX a p O fP c j hj _ _))
    (fun _ => PFormD.bot _ _ _ _ _ _ _ _ _)
end rpf
end Headline.PRun
namespace Headline.PForm
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall
variable {w : ℕ} {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
  {N : Machine w 1021} {O : Oracle w}
theorem PFormD.dite_pos {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {n : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo n)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo n) (h : c) :
    @PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo n d1 d2 =
      PFormD.ofEq (dif_pos h) (d1 h) := dif_pos h
end Headline.PForm
end
section
set_option autoImplicit false
namespace Headline.WSeg
open OblivRAM Headline.WOram Headline.WIdeal Headline.WSim Headline.PRun Headline.PForm Headline.PProc
variable {w K m₁ m₂ : ℕ}
section cfg
variable (NP : ℕ) (hNP : 0 < NP) (S : ℕ → Trace)
noncomputable def cstep (p : List (PIns (MS w) w)) (x : CSt w NP) : CSt w NP :=
  ((ievl NP hNP p x.1 x.2.1 S x.2.2).1, (ievl NP hNP p x.1 x.2.1 S x.2.2).2.1, x.2.2 + cntQ p)
end cfg
end Headline.WSeg
end
section
set_option autoImplicit false
namespace Headline.WRel
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched
section wpw
variable {w KR m₁ m₂ : ℕ} (Pb : WOL.Pub w) {NL : ℕ} (A : OblivRAM.Adversary w NL)
noncomputable def WPW (n : ℕ → ℕ) (M : ℕ → Machine w KR) (fu Tl : ℕ → ℕ) (Sim : ℕ → ℕ → PMF (List Trace))
    (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type) (mν : (i : ℕ) → PMF (mU i))
    (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w) :
    WPar w KR m₁ m₂ where
  R := WOL.WR w
  Lab := WOL.WLab
  n := n
  M := M
  fu := fu
  Tl := Tl
  Sim := Sim
  κ := κ
  eU := fun _ => Unit
  eν := fun _ => PMF.pure ()
  eg := WOL.eg Pb A
  mU := mU
  mν := mν
  mG := mG
  qry := WOL.qry
  rcv := WOL.rcv Pb
  rcvB := WOL.rcvB Pb
  absorb := WOL.absorb Pb
end wpw
section guard
open Headline.DOpP Headline.GCall Headline.DOp Headline.Dict Headline.PExec Headline.Regmap
def gokT (Sp C : ℕ) : ℕ → List Trace → Bool
  | _, [] => true
  | g, t :: ts => decide (∀ e ∈ t, e.2 < Sp) && decide (g + t.length ≤ C) && gokT Sp C (g + t.length) ts
end guard
section rel
open Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec
variable {w m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (P : WPar w 990 m₁ m₂)
  (ρ : P.R → WOL.WR w) (O : Oracle w)
section obA
open Headline.Rebuild Headline.WSeg Headline.XLoop Headline.PProc
variable {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
structure HypA (c nbB : ℕ) : Prop where
  ah : AHyp a c
  hL8 : 8 * a.L ≤ 2 ^ w
  hNL : NL < 2 ^ w
  pL : a.pL c = lookupP b.lv (b.cDf c) b.bB (b.nEf c) nbB
  nb : b.nEf c < 2 ^ nbB
  lv : lA b.lv ≤ b.bB
  NPb : b.bB + 3 * max (b.nEf c) 1 ≤ a.NP
  baseP : Pb.baseP = a.baseP
  sbP : Pb.sbP = a.sbP
  nL : Pb.nL c = Dict.cnt (a.pL c)
  gk : gokT a.SpP (a.CP c) (sumLen b.L (b.ipF c))
    ((List.range (Dict.cnt (a.pL c))).map fun k => b.L.getD (b.ipF c + k) []) = true
  sp : ∀ j < a.L, ∀ y, a.sbP ≤ y → y < a.sbP + 990 →
    ¬ (a.csb j ≤ y ∧ y < a.csb j + 990) ∧ ¬ (a.cbase j ≤ y ∧ y < a.cbase j + a.cSp j)
end obA
section obB
open Headline.Rebuild Headline.WSeg Headline.XLoop Headline.PProc Headline.Seg
variable (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
theorem dite_pos_goal {bP SpP sbP : ℕ} {MP : Machine w 960} {fP NP : ℕ} {hNP : 0 < NP}
    {N : Machine w 1021} {O : Oracle w} {P Q : Regs w 1021 → Prop} {c : Prop} {dec : Decidable c}
    {S1 : c → PhS N O P Q} {S2 : ¬c → PhS N O P Q} {mi mo : Md} {k : ℕ}
    (d1 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S1 h) mi mo k)
    (d2 : ∀ h, PFormD bP SpP sbP MP fP NP hNP (S2 h) mi mo k) (h : c) {V' : Type} {ν' : PMF V'}
    {prog' : V' → List (PIns (CS w) w)}
    (hV : (d1 h).V = V') (hν : HEq (d1 h).ν ν') (hp : HEq (d1 h).prog prog') :
    (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).V = V' ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).ν ν' ∧
    HEq (@PFormD.dite w bP SpP sbP MP fP NP hNP N O P Q c dec S1 S2 mi mo k d1 d2).prog prog' := by
  rw [PFormD.dite_pos _ _ h]
  exact ⟨hV, hν, hp⟩
end obB
end rel
end Headline.WRel
end
section
set_option autoImplicit false
namespace Headline.WRelF
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
def LayL (a : APar w) : Prop :=
  (∀ j, a.csb j + 990 ≤ a.cbase j) ∧
    ∀ i j, i ≠ j → ∀ y, a.csb i ≤ y → y < a.cbase i + a.cSp i → y < a.csb j ∨ a.cbase j + a.cSp j ≤ y
section tape
variable {K : ℕ}
def tc {M M' : Machine w K} {f f' : ℕ} (hM : M = M') (hf : f = f') (u : Fin f → Tape.Coin M) :
    Fin f' → Tape.Coin M' := by
  subst hM; subst hf; exact u
end tape
section full
open Headline.XLoop Headline.Seg OblivHT OblivHT2
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
structure HypF0 (c j : ℕ) : Prop where
  hj : j < a.L
  hjK : j < b.KL
  hf : a.full c j = true
  full : ∀ j', a.full c j' = fullR b.KL (c / b.P0) j'
  hL8 : 8 * a.L ≤ 2 ^ w
  hw : 990 < 2 ^ w
  hP : 0 < b.P0
  hK : 0 < b.KL
  hcT : c < b.T
  lay : LayL a
  lvl : Pb.lvl (bt b.KL (c / b.P0) j) = j
  csb : Pb.csb j = a.csb j
  cbase : Pb.cbase j = a.cbase j
end full
end Headline.WRelF
end
section
set_option autoImplicit false
namespace Headline.WRelI
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section hyp
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem P0_pos : 0 < 2 ^ l0 lam := Nat.two_pow_pos _
end hyp
end Headline.WRelI
end
section
set_option autoImplicit false
namespace Headline.WRelR
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.WRelI Headline.Access Headline.Rebuild Headline.PRun Headline.HInst Headline.HBud Headline.RInst Headline.GRun Headline.Dict
section early
variable {P0 K : ℕ}
theorem div_due (hP : 0 < P0) {c : ℕ} (hd : due P0 (c + 1) = true) : (c + 1) / P0 = c / P0 + 1 := by
  have := div_pred hP hd
  simp only [Nat.add_sub_cancel] at this
  omega
end early
end Headline.WRelR
end
section
set_option autoImplicit false
namespace Headline.WRelR3
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
section restore
open Classical
noncomputable def rst {m₁ m₂ : ℕ} (E : ℕ → Prop) (xs : ℕ → WSys.XSt w 990 m₁ m₂)
    (ω : WS w 990 m₁ m₂ (WOL.WR w)) : WS w 990 m₁ m₂ (WOL.WR w) :=
  { ω with
    sl := fun i => if E i then .real (xs i) else ω.sl i
    r := { ω.r with wt := [] } }
end restore
section rel
open Classical OblivHT OblivHT2 Headline.XLoop Headline.Seg
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
def EL (c j : ℕ) (xe : ℕ → Bool) (i : ℕ) : Prop :=
  ∃ j' < j, a.full c j' = true ∧ xe j' = true ∧ bt b.KL (c / b.P0) j' = i
def ExtD (X : ℕ) (xs : ℕ → WSys.XSt w 990 m₁ m₂) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) : Prop :=
  ω.sl X = .emp ∧ badX (ω.gl X) (xs X).S₁ (xs X).S₂ = false ∧
    ∃ r3 mem3 te, Tape.detRun (M X) O (fu X) (ue X) (setIn (xs X).r extractCmd) (xs X).mem =
      some (r3, mem3, te) ∧ ω.out X = extA (readArr (n X) mem3) ∧ ω.r.pend X = te
def WE (c j : ℕ) (xe : ℕ → Bool) (xs : ℕ → WSys.XSt w 990 m₁ m₂) (r : WOL.WR w) : List (Ent w) :=
  ((List.range j).filter fun j' => a.full c j' && xe j').flatMap fun j' =>
    WOL.freshSt Pb (bt b.KL (c / b.P0) j') r (xs (bt b.KL (c / b.P0) j')).S₁
      (xs (bt b.KL (c / b.P0) j')).S₂
end rel
section gbdue
open OblivHT OblivHT2 Headline.XLoop Headline.Seg
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
def DVGx (cD nE : ℕ) (fl : ℕ → Bool) (q : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (D : Fin a.NP → Word w) : Prop :=
  ∃ (mL : Mem w) (σ : ℕ → ℕ → Bool) (St : ℕ → (Fin m₁ → OblivHT.Elem w) × (Fin m₂ → OblivHT.Elem w)),
    (∀ j : Fin a.NP, D j = mL j) ∧
    Rep mL b.lv cD b.bB nE (ω.r.V ++ arr mL b.bB nE) ∧
    (∀ e ∈ ω.r.V, tagSt (e 1) = 0) ∧
    BOk a.L fl St σ (arr mL b.bB nE) ∧
    (∀ j < a.L, fl j = true → ∀ x, ω.sl (bt b.KL q j) = .real x → St j = (x.S₁, x.S₂)) ∧
    (∀ j < a.L, fl j = true → MarkInv Pb (bt b.KL q j) ω.r.lg (q * b.P0) (σ j))
def GoodRc (c : ℕ) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP) : Prop :=
  ∃ (rh : Regs w 1021) (mh : Mem w) (t : Trace) (ds : DS w) (bh : Hist w),
    x.1.2 = (some (rh, mh, t), ds, bh) ∧
    x.1.1 = ω.r.h ∧ ω.r.c = c + 1 ∧ phOf rh = 10 ∧ Ok (c + 1) rh ∧
    x.2.2 = ω.r.ip ∧ ω.r.ip = b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) ∧ ω.r.L = b.L ∧
    gcnt rh ≤ sumLen b.L x.2.2 ∧ t = ω.r.tr ∧ rh anR = ω.r.an ∧
    DVGx a Pb b A n M fu Tl Sim κ mU mν mG (b.cDf c + 1) (b.nEf c) (a.full c) (c / b.P0) ω x.2.1 ∧
    (∀ j < a.L, a.full c j = true → c + 1 < b.T → SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j ω mh) ∧
    (∀ q ∈ ω.r.lg, q.1 ≤ c) ∧ ω.r.wt = [] ∧ VL b.P0 c (c + 1) ω.r
def GoodR (c : ℕ) (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i)) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St)
    (x : CSt w a.NP) : Prop :=
  ∃ xs : ℕ → WSys.XSt w 990 m₁ m₂,
    GoodRc a Pb b O A n M fu Tl Sim κ mU mν mG c (rst (EL a b c a.L xe) xs ω) x ∧
    (∀ j' < a.L, a.full c j' = true → xe j' = true →
      ExtD Pb O A n M fu Tl Sim κ mU mν mG (bt b.KL (c / b.P0) j') xs ue ω ∧
      ∀ rh mh t ds bh, x.1.2 = (some (rh, mh, t), ds, bh) →
        SlotG a b (WPW Pb A n M fu Tl Sim κ mU mν mG) O c j' (rst (EL a b c a.L xe) xs ω) mh) ∧
    ω.r.wt = WE a Pb b c a.L xe xs ω.r
structure HypCR (c : ℕ) : Prop where
  ah : AHyp a c
  pI : a.pI c = insertP b.lv (b.cDf c)
  cD : b.cDf c + 1 < 2 ^ b.lv
  bB : lA (b.lv + 1) ≤ b.bB
  NPb : b.bB + 3 * max (b.nEf c) 1 ≤ a.NP
  due : a.due (c + 1) = true
  Pdue : Pb.due (c + 1) = true
  baseP : Pb.baseP = a.baseP
  sbP : Pb.sbP = a.sbP
  nI : Pb.nI c = Dict.cnt (a.pI c)
  gk : gokT a.SpP (a.CP c) (sumLen b.L (b.ipF c + Dict.cnt (a.pL c)))
    ((List.range (Dict.cnt (a.pI c))).map fun k => b.L.getD (b.ipF c + Dict.cnt (a.pL c) + k) []) = true
end gbdue
end Headline.WRelR3
end
section
set_option autoImplicit false
namespace Headline.WRelR4
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild
variable {w : ℕ}
section chain
open Classical OblivHT OblivHT2 Headline.WRelR3
variable {m₁ m₂ : ℕ} (a : APar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
variable (hw : 990 < 2 ^ w) (fP : ℕ) (fC : ℕ → ℕ) (hLw : a.L < 2 ^ w)
  (hcC : ∀ j < a.L, a.cC j < 2 ^ w * 2 ^ w)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x)) (c : ℕ)
  (hfR : ∀ j < a.L, a.full c j = true → fullR b.KL (c / b.P0) j = true)
  (hM : ∀ j < a.L, a.full c j = true → M (bt b.KL (c / b.P0) j) = a.Mc c j)
  (hfu : ∀ j < a.L, a.full c j = true → fu (bt b.KL (c / b.P0) j) = fC j)
structure LevR (c j : ℕ) (xe : ℕ → Bool) : Prop where
  emp : a.full c j = false → fullR b.KL (c / b.P0) j = false
  F0 : a.full c j = true → HypF0 a Pb b c j
  ext : a.full c j = true → extIf (Lab := WOL.WLab) b.P0 b.KL b.T c (bt b.KL (c / b.P0) j) =
    if c + 1 = b.T ∨ xe j = true then [Ev.ext (bt b.KL (c / b.P0) j)] else []
  src : a.full c j = true → xe j = true → bt b.KL (c / b.P0) j ∈ Pb.srcs c
  nsrc : a.full c j = true → xe j = false → bt b.KL (c / b.P0) j ∉ Pb.srcs c
  cost : a.full c j = true → ∃ Cb Ce : ℝ, HTCostX (n (bt b.KL (c / b.P0) j)) m₁ m₂ (M (bt b.KL (c / b.P0) j))
    (fu (bt b.KL (c / b.P0) j)) Cb (a.cC j) Ce (a.cSp j)
end chain
section xshape
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
theorem sLevX_xl (c j : ℕ) (hj : j < a.L) (hx : p.xl c j = true) :
    (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j).V = (Unit × (Fin (fE j) → Tape.Coin (cExt a p c j).M)) ∧
    HEq (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j).ν
      ((pfD_sGoX a p O hw fP c j hj hx).ν.bind fun u =>
        (pfD_sExt a p O hw fP fE c j (hcCE j hj) (by omega) (hlay j hj)).ν.map fun v => (u, v)) ∧
    HEq (pfD_sLevX a p O hw fP hlay fE hLw hcCE c j).prog
      (fun v : Unit × (Fin (fE j) → Tape.Coin (cExt a p c j).M) =>
        (pfD_sGoX a p O hw fP c j hj hx).prog v.1 ++
          (pfD_sExt a p O hw fP fE c j (hcCE j hj) (by omega) (hlay j hj)).prog v.2) := by
  unfold pfD_sLevX
  rw [PFormD.dite_pos _ _ hj]
  simp only [id]
  dsimp only [PFormD.ofEq]
  exact dite_pos_goal _ _ hx rfl HEq.rfl HEq.rfl
end xshape
section inst
open Headline.WRelI Headline.WRelR Headline.WRelR3 Headline.HInst Headline.HBud Headline.RInst Headline.GRun
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem bt_lt (T c j : ℕ) (hT : T ≤ 2 ^ w) (hcT : c < T) (hf : fullR (KK N lam) (c / 2 ^ l0 lam) j = true) :
    bt (KK N lam) (c / 2 ^ l0 lam) j < 2 ^ w :=
  lt_of_le_of_lt (fullR_bt (KK N lam) _ j hf).2.2
    (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_lt_of_le hcT hT))
theorem hMI (T c j : ℕ) (hT : T ≤ 2 ^ w) (hcT : c < T) (hf : (aJ hX hC h).full c j = true) :
    WInst.MW hX h (bt (KK N lam) (c / 2 ^ l0 lam) j) = (aJ hX hC h).Mc c j := by
  have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
  have hXw := bt_lt T c j hT hcT hfR
  show (if bt (KK N lam) (c / 2 ^ l0 lam) j < 2 ^ w then
      Mlv hX h (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)) (bt (KK N lam) (c / 2 ^ l0 lam) j)
      else Headline.WHyb.haltM) = Mlv hX h j (bt (KK N lam) (c / 2 ^ l0 lam) j)
  rw [if_pos hXw, (fullR_bt (KK N lam) _ j hfR).2.1]
theorem hfuI (c j : ℕ) (hf : (aJ hX hC h).full c j = true) :
    WInst.fW hX h (bt (KK N lam) (c / 2 ^ l0 lam) j) = fCv hX h j := by
  have hfR : fullR (KK N lam) (c / 2 ^ l0 lam) j = true := hf
  show fCv hX h (tgt (KK N lam) (bt (KK N lam) (c / 2 ^ l0 lam) j)) = fCv hX h j
  rw [(fullR_bt (KK N lam) _ j hfR).2.1]
end inst
end Headline.WRelR4
end
section
set_option autoImplicit false
namespace Headline.WRelR5
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WRel Headline.Access Headline.Rebuild
variable {w : ℕ}
section xl
noncomputable def itProg (bP SpP C : ℕ) (q : ℕ → List (LIns (DS w) w)) (g : ℕ → GOp w) (j : ℕ) :
    List (PIns (CS w) w) :=
  dopProg bP SpP (q j) C ++ [PIns.up (detU (Flat.glS (g j) j))]
def wrX (m mL : Mem w) (xa0 xout j k : ℕ) : Mem w := fun y =>
  if xout + j ≤ y ∧ y < xout + j + k then mL (xa0 + (y - xout)) else m y
end xl
section shapes
noncomputable def cpreR (k : ℕ) (r : Regs w 1021) : Regs w 1021 := setPh (CPhase.cpre (setLx (zW r 990) 990)) (k + 1)
end shapes
end Headline.WRelR5
end
section
set_option autoImplicit false
namespace Headline.WRelGM
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.Access Headline.Dict Headline.DView Headline.Contr Headline.WMark Headline.GCall Headline.WIdeal Headline.PRun CombX.Call Headline.WDoom Headline.CCall Headline.DOpP Headline.DOp Headline.Regmap Headline.PForm Headline.PExec Headline.WSeg CombX.Wrap Headline.PProc Headline.WSim Headline.Rebuild Headline.WRelR3
variable {w : ℕ}
section gm
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon a p m₁ m₂) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
def MrgM (c : ℕ) (u : mU ((c + 1) / b.P0)) (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (mh : Mem w) : Prop :=
  badIn (mG ((c + 1) / b.P0) ω.r ω.out u) = true ∨
    view (a.cbase (p.tj (c + 1))) (a.cSp (p.tj (c + 1))) mh = OblivHT.loadArr (mG ((c + 1) / b.P0) ω.r ω.out u)
end gm
end Headline.WRelGM
end
section
set_option autoImplicit false
namespace Headline.WRelR6
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WRel Headline.Access Headline.Rebuild Headline.WRelR5
variable {w : ℕ}
section chain
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c' : ℕ)
noncomputable abbrev dXc (k : ℕ) :=
  PFormD.chain a.baseP a.SpP a.sbP a.MP fP a.NP a.hNP (I16 c') _ .spl (fun j => qi_I16 a _ c' j)
    (pfD_sLevX a p O hw fP hlay fE hLw hcCE c') k
noncomputable def xtp (j : ℕ) (hj : j < a.L) (hx : p.xl c' j = true)
    (v : (pfD_sLevX a p O hw fP hlay fE hLw hcCE c' j).V) : Fin (fE j) → Tape.Coin (cExt a p c' j).M :=
  (cast (WRelR4.sLevX_xl a p O hw fP hlay fE hLw hcCE c' j hj hx).1 v).2
noncomputable def xtN : (k : ℕ) → (dXc a p O hw fP hlay fE hLw hcCE c' k).V → (j : ℕ) → j < a.L →
    p.xl c' j = true → Fin (fE j) → Tape.Coin (cExt a p c' j).M
  | 0, _, _, _, _ => Classical.ofNonempty
  | k + 1, v, j, hj, hx =>
    if h : k = j then by subst h; exact xtp a p O hw fP hlay fE hLw hcCE c' k hj hx v.2
    else xtN k v.1 j hj hx
def mrgN (m0 : Mem w) (mem3 : ℕ → Mem w) : ℕ → Mem w
  | 0 => m0
  | k + 1 => if p.xl c' k = true then merge (a.cbase k) (a.cSp k) (mrgN m0 mem3 k) (mem3 k) else mrgN m0 mem3 k
end chain
section comp
variable (a : APar w) (p : RPar w) (O : Oracle w) (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w) (c' : ℕ)
noncomputable def pA : List (PIns (CS w) w) :=
  [PIns.up (detU fun r m => (r10U r, m, []))] ++
    (List.range p.nX).flatMap (itProg a.baseP a.SpP (p.CX c') (qX p.xa0) (gX p.xout))
noncomputable def pB (vA : OblivCircuit.Circuit.Tape (p.cA c')) : List (PIns (CS w) w) :=
  [PIns.up (detU fun r m => (setLx (setPh r 13) 0, m, []))] ++
  ([PIns.up (detU fun r m => (spR (setLx r 990), svMem a.sbP r m 990, svTr a.sbP 990))] ++
  ([PIns.up (detU fun r m => (PerfORAM.EmbedR.setIdx (cpreR 14 r) (p.cA c').length,
      OblivCircuit.Circuit.run (p.cA c') vA m, [] ++ PerfORAM.EmbedR.circTrace (p.cA c')))] ++
   [PIns.up (detU fun r m => (setLv (setLx (setPh r 16) 0) 0, m, []))]))
noncomputable def pD (vB : OblivCircuit.Circuit.Tape (p.cB c')) : List (PIns (CS w) w) :=
  [PIns.up (detU fun r m => (xlU a p r, m, []))] ++
  ([PIns.up (detU fun r m => (PerfORAM.EmbedR.setIdx (cpreR 19 r) (p.cB c').length,
      OblivCircuit.Circuit.run (p.cB c') vB m, [] ++ PerfORAM.EmbedR.circTrace (p.cB c')))] ++
   [PIns.up (detU fun r m => (setLx (setPh r 21) 0, m, []))])
noncomputable def p1020 (vA : OblivCircuit.Circuit.Tape (p.cA c'))
    (vX : (dXc a p O hw fP hlay fE hLw hcCE c' a.L).V) (vB : OblivCircuit.Circuit.Tape (p.cB c')) :
    List (PIns (CS w) w) :=
  pA a p c' ++ (pB a p c' vA ++ ((dXc a p O hw fP hlay fE hLw hcCE c' a.L).prog vX ++ pD a p c' vB))
end comp
end Headline.WRelR6
end
section
set_option autoImplicit false
namespace Headline.WRelR7
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WRel Headline.Access Headline.Rebuild Headline.WRelF Headline.WOram Headline.WSched Headline.HSched Headline.DView Headline.Contr Headline.WMark Headline.WDoom Headline.WSeg Headline.WSim Headline.WRelR3 Headline.WRelGM Headline.WRelR5
variable {w : ℕ}
section bld
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon a p m₁ m₂) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
structure HypB (c : ℕ) : Prop where
  hw : 990 < 2 ^ w
  X0 : 0 < (c + 1) / b.P0
  lay : LayL a
  d2 : ∀ y, R.d2 ≤ y → y < R.d2 + 3 * R.n2 (c + 1) →
    y < a.csb (p.tj (c + 1)) ∨ a.cbase (p.tj (c + 1)) + a.cSp (p.tj (c + 1)) ≤ y
  hne : ∀ j < a.L, a.full c j = true → bt b.KL (c / b.P0) j ≠ (c + 1) / b.P0
  bpre : Pb.bpre ((c + 1) / b.P0) = []
  bpost : Pb.bpost ((c + 1) / b.P0) = svTr (a.csb (p.tj (c + 1))) 990
  cbase : Pb.cbase (Pb.lvl ((c + 1) / b.P0)) = a.cbase (p.tj (c + 1))
end bld
end Headline.WRelR7
end
section
set_option autoImplicit false
namespace Headline.WRelR8
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WRel Headline.Access Headline.Rebuild Headline.WRelF Headline.WOram Headline.WSched Headline.HSched Headline.DView Headline.Contr Headline.WMark Headline.WDoom Headline.WSeg Headline.WSim Headline.WRelR3 Headline.WRelGM Headline.WRelR5 Headline.WRelR6 Headline.WRelR7
variable {w : ℕ}
section gd
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (R : RCon a p m₁ m₂) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
structure HypD (c : ℕ) (v : OblivCircuit.Circuit.Tape (p.cC (c + 1))) : Prop where
  hw : 990 < 2 ^ w
  hS : Sched a p
  due : a.due (c + 1) = true
  P0d : (c + 1) % b.P0 = 0
  p0 : Pb.p0 = b.P0
  lay : LayL a
  btS : ∀ j < a.L, a.full c j = true → p.xl (c + 1) j = false → j ≠ p.tj (c + 1) →
    bt b.KL ((c + 1) / b.P0) j = bt b.KL (c / b.P0) j
  btT : bt b.KL ((c + 1) / b.P0) (p.tj (c + 1)) = (c + 1) / b.P0
  btle : ∀ j < a.L, a.full c j = true → bt b.KL (c / b.P0) j ≤ c / b.P0
  nT : n ((c + 1) / b.P0) = R.nT (p.tj (c + 1))
  stSp : 3 * R.nT (p.tj (c + 1)) + 3 * m₁ + 3 * m₂ ≤ a.cSp (p.tj (c + 1))
  frC : ∀ j < a.L, ∀ y, a.csb j ≤ y → y < a.cbase j + a.cSp j → ∀ m : Mem w,
    OblivCircuit.Circuit.run (p.cC (c + 1)) v m y = m y
  bB : b.bB = p.bB
  nE : b.nEf (c + 1) = R.nE (c + 1)
  cD : b.cDf (c + 1) = 0
  hA : ∀ l < p.nB (c + 1), p.bB + l < a.NP
  nB : Pb.nB c = p.nB (c + 1)
  hnBw : p.nB (c + 1) + 1 < 2 ^ w
  ipS : b.ipF (c + 1) = b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + Pb.nA c + Pb.nB c
  trD : Pb.trD c = WRelQ.trDg a p c
  gk : gokT a.SpP (p.CB (c + 1)) (sumLen b.L (b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + Pb.nA c))
    ((List.range (p.nB (c + 1))).map fun l =>
      b.L.getD (b.ipF c + Dict.cnt (a.pL c) + Dict.cnt (a.pI c) + Pb.nA c + l) []) = true
end gd
end Headline.WRelR8
end
section
set_option autoImplicit false
namespace Headline.WRelR10
open OblivRAM OblivRAMLib Headline.WOram Headline.WSched Headline.HSched Headline.WRel Headline.WRelF Headline.WRelI Headline.WRelR Headline.WRelQ Headline.Access Headline.Rebuild Headline.HInst Headline.HBud Headline.RInst Headline.GRun
section inst
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem divJ {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) :
    (c + 1) / 2 ^ l0 lam = c / 2 ^ l0 lam + 1 := div_due P0_pos hd
theorem hxfI {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (pJ hX hC h).xl (c + 1) j = true →
      (withR (aJ hX hC h) (pJ hX hC h)).full c j = true := by
  intro j _ hx
  have h1 := xlR_full (KK N lam) ((c + 1) / 2 ^ l0 lam) j hx
  rw [divJ hd, Nat.add_sub_cancel] at h1
  exact h1
end inst
section inst2
variable {w N lam : ℕ} (hX : CombXAStmt) (hC : AccC) (h : Hard w N lam)
theorem hMeI (T : ℕ) (L : List Trace) (hT : T ≤ 2 ^ w) {c : ℕ} (hcT : c < T) (hd : due (2 ^ l0 lam) (c + 1) = true) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (pJ hX hC h).xl (c + 1) j = true →
      WInst.MW hX h (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j) =
        (cExt (withR (aJ hX hC h) (pJ hX hC h)) (pJ hX hC h) (c + 1) j).M :=
  fun j hj hx => WRelR4.hMI hX hC h T c j hT hcT (hxfI hX hC h hd j hj hx)
theorem hfueI (T : ℕ) (L : List Trace) {c : ℕ} (hd : due (2 ^ l0 lam) (c + 1) = true) :
    ∀ j < (withR (aJ hX hC h) (pJ hX hC h)).L, (pJ hX hC h).xl (c + 1) j = true →
      WInst.fW hX h (bt (bpI hX hC h T L).KL (c / (bpI hX hC h T L).P0) j) = fCv hX h j :=
  fun j hj hx => WRelR4.hfuI hX hC h c j (hxfI hX hC h hd j hj hx)
end inst2
end Headline.WRelR10
end
section
set_option autoImplicit false
namespace Headline.WRelR12
open OblivRAM OblivRAMLib OblivRAMLib.Machine CombX.Wrap CombX.Call Headline.Regmap Headline.Dict Headline.PExec Headline.PProc Headline.Seg Headline.DOpP Headline.XLoop Headline.DOp Headline.GCall Headline.PForm Headline.CCall CombX.CallGe CombX.SubLaw Headline.RSeg Headline.BCall Headline.PRun Headline.WIdeal Headline.WRel Headline.Access Headline.Rebuild Headline.WRelF Headline.WOram Headline.WSched Headline.HSched Headline.DView Headline.Contr Headline.WMark Headline.WDoom Headline.WSeg Headline.WSim Headline.WRelR3 Headline.WRelGM Headline.WRelR5 Headline.WRelR6 Headline.WRelR7 Headline.WRelR8 Headline.WRelR4
variable {w : ℕ}
section mrg
variable {m₁ m₂ : ℕ} (a : APar w) (p : RPar w) (Pb : WOL.Pub w) (b : BP) (O : Oracle w)
  {NL : ℕ} (A : OblivRAM.Adversary w NL) (n : ℕ → ℕ) (M : ℕ → Machine w 990) (fu Tl : ℕ → ℕ)
  (Sim : ℕ → ℕ → PMF (List Trace)) (κ : (i : ℕ) → OblivHT2.StashKernel w (n i) m₁ m₂) (mU : ℕ → Type)
  (mν : (i : ℕ) → PMF (mU i))
  (mG : (i : ℕ) → WOL.WR w → (ℕ → ℕ → OblivHT.Elem w) → mU i → Fin (n i) → OblivHT.Elem w)
  (hw : 990 < 2 ^ w) (fP : ℕ)
  (hlay : ∀ j < a.L, ∀ x, ((a.csb j ≤ x ∧ x < a.csb j + 990) ∨ (a.cbase j ≤ x ∧ x < a.cbase j + a.cSp j)) →
    (x < a.baseP ∨ a.baseP + a.SpP ≤ x) ∧ (x < a.sbP ∨ a.sbP + 960 ≤ x))
  (fE : ℕ → ℕ) (hLw : a.L < 2 ^ w) (hcCE : ∀ j < a.L, p.cCE j < 2 ^ w * 2 ^ w)
def MrgHyp (c : ℕ)
    (hMe : ∀ j < a.L, p.xl (c + 1) j = true → M (bt b.KL (c / b.P0) j) = (cExt a p (c + 1) j).M)
    (hfue : ∀ j < a.L, p.xl (c + 1) j = true → fu (bt b.KL (c / b.P0) j) = fE j) : Prop :=
  ∀ (xe : ℕ → Bool) (ue : (i : ℕ) → Fin (fu i) → Tape.Coin (M i))
    (ω : (WPW Pb A n M fu Tl Sim κ mU mν mG).St) (x : CSt w a.NP)
    (vA : OblivCircuit.Circuit.Tape (p.cA (c + 1))) (vX : (dXc a p O hw fP hlay fE hLw hcCE (c + 1) a.L).V),
    GoodR a Pb b O A n M fu Tl Sim κ mU mν mG c xe ue ω x →
    (∀ j, xe j = p.xl (c + 1) j) →
    (∀ j (hj : j < a.L) (hx : p.xl (c + 1) j = true),
      xtN a p O hw fP hlay fE hLw hcCE (c + 1) a.L vX j hj hx =
        WRelF.tc (hMe j hj hx) (hfue j hj hx) (ue (bt b.KL (c / b.P0) j))) →
    ∃ K : PMF (mU ((c + 1) / b.P0) × OblivCircuit.Circuit.Tape (p.cB (c + 1))),
      K.map Prod.fst = mν ((c + 1) / b.P0) ∧
      K.map Prod.snd = PMF.uniformOfFintype (OblivCircuit.Circuit.Tape (p.cB (c + 1))) ∧
      ∀ q ∈ K.support, ∀ rh' mh' t' ds' bh', (cstep a.NP a.hNP (fun k => b.L.getD k [])
          ((p1020 a p O hw fP hlay fE hLw hcCE (c + 1) vA vX q.2).map liftH) x).1.2 =
            (some (rh', mh', t'), ds', bh') →
        MrgM a p Pb b A n M fu Tl Sim κ mU mν mG c q.1 { ω with r := WOL.stC Pb c ω.r } mh'
end mrg
end Headline.WRelR12
end


