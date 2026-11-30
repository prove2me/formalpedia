-- Prove2me | Definitions.hex_6d.hex_69.Def_CCT_TM_BASE
-- name    : CCT_TM_BASE
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:16:56.322727+00:00
-- url     : https://prove2.me/theorems/6d6971b6-cb0d-5d8d-8024-839256377723
-- title:
--   Integer semantics for structured word programs and terminal-machine interfaces
-- statement:
--   An integer-valued big-step semantics $\mathrm{IExec}_K$ for the structured word language, in which every register and array value satisfies $|x|\le K$, together with the simulation theorem: when $K<2^{W-1}$, an integer run is reproduced step for step by the $W$-bit word machine. Also included: a program logic (runs with cost bounds and postconditions, counted and potential-driven loops), a weakest-precondition calculus for loop-free code, the memory layout of the terminal machine, `Prop`-valued specifications of its subprograms (counting sort into CSR form, strongly connected components, one merge round, merge sort, greedy cover, final phase, tree sums), and a verified counting sort meeting the CSR specification.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_a8.hex_aa.Def_CCT_HLCore

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

abbrev NV : ℕ := 64
abbrev NA : ℕ := 32

def hcfg : Cfg := ⟨-1, -2, by decide⟩

def TONE : ℤ := -3
def TA : ℤ := -4
def TB : ℤ := -5
def TN : ℤ := -6

def vaddr (x : Fin NV) : ℤ := -(16 + (x : ℤ))
def aaddr (t : Fin NA) (k : ℕ) : ℤ := -(100 + 32 * (k : ℤ) + (t : ℤ))

def Tmp (a : ℤ) : Prop := -15 ≤ a ∧ a ≤ -1

theorem upd_eq {W : ℕ} (m : ℤ → BitVec W) (a : ℤ) (v : BitVec W) (x : ℤ) :
    upd m a v x = if x = a then v else m x := rfl

@[simp] theorem upd_same {W : ℕ} (m : ℤ → BitVec W) (a : ℤ) (v : BitVec W) : upd m a v a = v := by
  simp [upd_eq]

theorem upd_ne {W : ℕ} (m : ℤ → BitVec W) (a : ℤ) (v : BitVec W) (x : ℤ) (h : x ≠ a) :
    upd m a v x = m x := by simp [upd_eq, h]

theorem upd_upd {W : ℕ} (m : ℤ → BitVec W) (a : ℤ) (v w : BitVec W) :
    upd (upd m a v) a w = upd m a w := by
  funext x; simp only [upd_eq]; split_ifs <;> rfl

def bnatF (dst : ℤ) : ℕ → ℕ → Stmt
  | 0, _ => .op (.sub dst dst dst)
  | f + 1, n =>
    if n = 0 then .op (.sub dst dst dst)
    else if n % 2 = 0 then .seq (bnatF dst f (n / 2)) (.op (.add dst dst dst))
    else .seq (bnatF dst f (n / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE)))

def bnat (dst : ℤ) (n : ℕ) : Stmt := bnatF dst n n

theorem bnatF_fuel (dst : ℤ) : ∀ f g n : ℕ, n ≤ f → n ≤ g → bnatF dst f n = bnatF dst g n := by
  intro f
  induction f with
  | zero =>
    intro g n hf _
    have : n = 0 := by omega
    subst this; cases g <;> simp [bnatF]
  | succ f ih =>
    intro g n hf hg
    by_cases hn : n = 0
    · subst hn; cases g <;> simp [bnatF]
    · obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
      simp only [bnatF, if_neg hn]
      rw [ih g' (n / 2) (by omega) (by omega)]

theorem bnat_zero (dst : ℤ) : bnat dst 0 = .op (.sub dst dst dst) := rfl

theorem bnat_succ (dst : ℤ) (k : ℕ) : bnat dst (k + 1) =
    if (k + 1) % 2 = 0 then .seq (bnat dst ((k + 1) / 2)) (.op (.add dst dst dst))
    else .seq (bnat dst ((k + 1) / 2)) (.seq (.op (.add dst dst dst)) (.op (.add dst dst TONE))) := by
  unfold bnat
  rw [bnatF, if_neg (Nat.succ_ne_zero k), bnatF_fuel dst k ((k + 1) / 2) ((k + 1) / 2) (by omega) le_rfl]

theorem bnat_exec {W : ℕ} (O : IntegerQuery → IntegerAnswer) (dst : ℤ) (hd : dst ≠ TONE) (n : ℕ) :
    ∀ m : ℤ → BitVec W, m TONE = 1 →
      Exec hcfg O (bnat dst n) m (bnat dst n).size [] (upd m dst (BitVec.ofNat W n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hone
    match n with
    | 0 =>
      rw [bnat_zero]
      have := Exec.op (cfg := hcfg) (O := O) (.sub dst dst dst) m
      simp only [Op.eval, BitVec.sub_self] at this
      simpa [Stmt.size] using this
    | k + 1 =>
      have hlt : (k + 1) / 2 < k + 1 := by omega
      have E := ih _ hlt m hone
      by_cases hev : (k + 1) % 2 = 0
      · rw [bnat_succ, if_pos hev]
        have E2 := Exec.op (cfg := hcfg) (O := O) (.add dst dst dst) (upd m dst (BitVec.ofNat W ((k + 1) / 2)))
        have E3 := Exec.seq _ _ _ _ _ _ _ _ _ E E2
        simp only [Op.eval, upd_upd, List.append_nil] at E3
        have hv : (upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst) = BitVec.ofNat W (k + 1) := by
          rw [upd_same, ← BitVec.ofNat_add]; congr 1; omega
        rw [hv] at E3
        simpa [Stmt.size] using E3
      · rw [bnat_succ, if_neg hev]
        have E2 := Exec.op (cfg := hcfg) (O := O) (.add dst dst dst) (upd m dst (BitVec.ofNat W ((k + 1) / 2)))
        simp only [Op.eval, upd_upd] at E2
        have E3 := Exec.op (cfg := hcfg) (O := O) (.add dst dst TONE)
          (upd m dst (upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst))
        simp only [Op.eval, upd_upd] at E3
        have E4 := Exec.seq _ _ _ _ _ _ _ _ _ E (Exec.seq _ _ _ _ _ _ _ _ _ E2 E3)
        simp only [List.append_nil] at E4
        have hv : (upd m dst (upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst) dst +
            upd m dst (upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst +
            upd m dst (BitVec.ofNat W ((k + 1) / 2)) dst) TONE) = BitVec.ofNat W (k + 1) := by
          simp only [upd_same, upd_ne _ _ _ _ (Ne.symm hd), hone]
          rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl]
          simp only [← BitVec.ofNat_add]; congr 1; omega
        rw [hv] at E4
        simpa [Stmt.size, Nat.add_assoc] using E4

def bconst (dst : ℤ) (c : ℤ) : Stmt :=
  if 0 ≤ c then .seq (.op (.one TONE)) (bnat dst c.toNat)
  else .seq (.op (.one TONE)) (.seq (bnat dst (-c).toNat)
    (.seq (.op (.sub TN TN TN)) (.op (.sub dst TN dst))))

theorem bconst_exec {W : ℕ} (O : IntegerQuery → IntegerAnswer) (dst : ℤ) (hd : dst ≠ TONE)
    (hdn : dst ≠ TN) (c : ℤ) (m : ℤ → BitVec W) :
    ∃ m', Exec hcfg O (bconst dst c) m (bconst dst c).size [] m' ∧ m' dst = BitVec.ofInt W c ∧
      ∀ x, x ≠ dst → x ≠ TONE → x ≠ TN → m' x = m x := by
  have E1 := Exec.op (cfg := hcfg) (O := O) (.one TONE) m
  have h1 : (Op.one TONE).eval m TONE = 1 := by simp [Op.eval, upd_eq]
  by_cases hc : 0 ≤ c
  · simp only [bconst, if_pos hc]
    have E2 := bnat_exec O dst hd c.toNat _ h1
    refine ⟨_, by simpa [Stmt.size] using Exec.seq _ _ _ _ _ _ _ _ _ E1 E2, ?_, ?_⟩
    · rw [upd_same, ← BitVec.ofInt_natCast]; congr 1; omega
    · intro x h1 h2 _; simp [upd_eq, Op.eval, h1, h2]
  · simp only [bconst, if_neg hc]
    have E2 := bnat_exec O dst hd (-c).toNat _ h1
    set m2 := upd ((Op.one TONE).eval m) dst (BitVec.ofNat W (-c).toNat)
    have E3 := Exec.op (cfg := hcfg) (O := O) (.sub TN TN TN) m2
    have E4 := Exec.op (cfg := hcfg) (O := O) (.sub dst TN dst) ((Op.sub TN TN TN).eval m2)
    have E5 := Exec.seq _ _ _ _ _ _ _ _ _ E1 (Exec.seq _ _ _ _ _ _ _ _ _ E2
      (Exec.seq _ _ _ _ _ _ _ _ _ E3 E4))
    refine ⟨_, by simpa [Stmt.size] using E5, ?_, ?_⟩
    · simp only [Op.eval, upd_same, upd_ne _ _ _ _ hdn, BitVec.sub_self, BitVec.zero_sub, m2]
      rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_neg]; congr 1; omega
    · intro x h1 h2 h3
      simp [Op.eval, upd_eq, h1, h2, h3, m2]

structure St (W : ℕ) where
  v : Fin NV → BitVec W
  a : Fin NA → ℕ → BitVec W
  e : ℕ → BitVec W

def St.setv {W : ℕ} (A : St W) (x : Fin NV) (w : BitVec W) : St W :=
  ⟨Function.update A.v x w, A.a, A.e⟩
def St.seta {W : ℕ} (A : St W) (t : Fin NA) (k : ℕ) (w : BitVec W) : St W :=
  ⟨A.v, Function.update A.a t (Function.update (A.a t) k w), A.e⟩
def St.sete {W : ℕ} (A : St W) (n : ℕ) (w : BitVec W) : St W :=
  ⟨A.v, A.a, Function.update A.e n w⟩

def St.nat {W : ℕ} (A : St W) (x : Fin NV) : ℕ := (A.v x).toInt.toNat

def Rep {W : ℕ} (m : ℤ → BitVec W) (A : St W) : Prop :=
  (∀ x, m (vaddr x) = A.v x) ∧ (∀ t k, m (aaddr t k) = A.a t k) ∧ (∀ n : ℕ, m n = A.e n)

theorem vaddr_ne_aaddr (x : Fin NV) (t : Fin NA) (k : ℕ) : vaddr x ≠ aaddr t k := by
  unfold vaddr aaddr; have : (x : ℕ) < 64 := x.isLt; omega
theorem vaddr_ne_nat (x : Fin NV) (n : ℕ) : vaddr x ≠ (n : ℤ) := by unfold vaddr; omega
theorem aaddr_ne_nat (t : Fin NA) (k n : ℕ) : aaddr t k ≠ (n : ℤ) := by unfold aaddr; omega
theorem vaddr_inj {x y : Fin NV} (h : vaddr x = vaddr y) : x = y := by
  unfold vaddr at h; ext; omega
theorem aaddr_inj {t s : Fin NA} {k l : ℕ} (h : aaddr t k = aaddr s l) : t = s ∧ k = l := by
  unfold aaddr at h; have : (t : ℕ) < 32 := t.isLt; have : (s : ℕ) < 32 := s.isLt
  constructor
  · ext; omega
  · omega
theorem tmp_ne_vaddr {a : ℤ} (h : Tmp a) (x : Fin NV) : a ≠ vaddr x := by
  unfold Tmp at h; unfold vaddr; omega
theorem tmp_ne_aaddr {a : ℤ} (h : Tmp a) (t : Fin NA) (k : ℕ) : a ≠ aaddr t k := by
  unfold Tmp at h; unfold aaddr; omega
theorem tmp_ne_nat {a : ℤ} (h : Tmp a) (n : ℕ) : a ≠ (n : ℤ) := by unfold Tmp at h; omega

theorem Rep.of_eq {W : ℕ} {m m' : ℤ → BitVec W} {A : St W} (h : Rep m A)
    (hm : ∀ x, ¬ Tmp x → m' x = m x) : Rep m' A := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun x => ?_, fun t k => ?_, fun n => ?_⟩
  · rw [hm _ (fun h => tmp_ne_vaddr h x rfl), h1]
  · rw [hm _ (fun h => tmp_ne_aaddr h t k rfl), h2]
  · rw [hm _ (fun h => tmp_ne_nat h n rfl), h3]

theorem Rep.tmp {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) {a : ℤ} (ha : Tmp a)
    (w : BitVec W) : Rep (upd m a w) A :=
  h.of_eq (fun x hx => by simp only [upd_eq]; rw [if_neg]; rintro rfl; exact hx ha)

theorem Rep.jump {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) : Rep (HL.setJ hcfg m) A := by
  unfold HL.setJ
  simp only [Op.eval]
  exact ((h.tmp (by unfold Tmp hcfg; decide) _).tmp (by unfold Tmp hcfg; decide) _).tmp
    (by unfold Tmp hcfg; decide) _

theorem Rep.setv {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) (x : Fin NV) (w : BitVec W) :
    Rep (upd m (vaddr x) w) (A.setv x w) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun t k => ?_, fun n => ?_⟩
  · simp only [upd_eq, St.setv, Function.update_apply]
    by_cases hy : y = x
    · subst hy; simp
    · rw [if_neg (fun e => hy (vaddr_inj e)), if_neg hy, h1]
  · simp only [upd_eq, St.setv]; rw [if_neg (fun e => vaddr_ne_aaddr x t k e.symm), h2]
  · simp only [upd_eq, St.setv]; rw [if_neg (fun e => vaddr_ne_nat x n e.symm), h3]

theorem Rep.seta {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) (t : Fin NA) (k : ℕ)
    (w : BitVec W) : Rep (upd m (aaddr t k) w) (A.seta t k w) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun n => ?_⟩
  · simp only [upd_eq, St.seta]; rw [if_neg (vaddr_ne_aaddr y t k), h1]
  · simp only [upd_eq, St.seta, Function.update_apply]
    by_cases hs : s = t
    · subst hs
      by_cases hl : l = k
      · subst hl; simp
      · rw [if_neg (fun e => hl (aaddr_inj e).2), h2]; simp [hl]
    · rw [if_neg (fun e => hs (aaddr_inj e).1), if_neg hs, h2]
  · simp only [upd_eq, St.seta]; rw [if_neg (fun e => aaddr_ne_nat t k n e.symm), h3]

theorem Rep.sete {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) (n : ℕ)
    (w : BitVec W) : Rep (upd m (n : ℤ) w) (A.sete n w) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun p => ?_⟩
  · simp only [upd_eq, St.sete]; rw [if_neg (vaddr_ne_nat y n), h1]
  · simp only [upd_eq, St.sete]; rw [if_neg (aaddr_ne_nat s l n), h2]
  · simp only [upd_eq, St.sete, Function.update_apply]
    by_cases hp : p = n
    · subst hp; simp
    · rw [if_neg (fun e => hp (by exact_mod_cast e)), if_neg hp, h3]

def readE {W : ℕ} (e : ℕ → BitVec W) (base : ℕ) : IntegerQuery :=
  let n := (e base).toNat
  let count := (e (base + 1)).toNat
  ⟨⟨n, (List.range count).map fun i =>
    ⟨(e (base + 4 + 3 * i)).toNat, (e (base + 5 + 3 * i)).toNat,
      (e (base + 6 + 3 * i)).toNat⟩⟩,
    (e (base + 2)).toNat, (e (base + 3)).toNat⟩

def writeE {W : ℕ} (e : ℕ → BitVec W) (base : ℕ) (Q : IntegerQuery) (Ans : IntegerAnswer) :
    ℕ → BitVec W :=
  fun a => if base ≤ a ∧ a < base + Q.graph.arcs.length then
      BitVec.ofNat W (Ans.flow.getD (a - base) 0)
    else if base + Q.graph.arcs.length ≤ a ∧ a < base + Q.graph.arcs.length + Q.graph.n then
      BitVec.ofNat W (if a - base - Q.graph.arcs.length ∈ Ans.shore then 1 else 0)
    else e a

theorem readQuery_rep {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) (q : Fin NV)
    (hq : 0 ≤ (A.v q).toInt) : readQuery m (vaddr q) = readE A.e (A.nat q) := by
  obtain ⟨h1, -, h3⟩ := h
  have hb : (m (vaddr q)).toInt = ((A.nat q : ℕ) : ℤ) := by
    rw [h1]; unfold St.nat; omega
  unfold readQuery readE
  simp only [hb]
  have e1 : ∀ j : ℕ, m ((A.nat q : ℤ) + j) = A.e (A.nat q + j) := fun j => by
    rw [← h3]; push_cast; rfl
  have e0 : m (A.nat q : ℤ) = A.e (A.nat q) := h3 _
  have k1 := e1 1; have k2 := e1 2; have k3 := e1 3
  have e4 : ∀ i : ℕ, m ((A.nat q : ℤ) + 4 + 3 * i) = A.e (A.nat q + 4 + 3 * i) := fun i => by
    rw [← h3]; push_cast; rfl
  have e5 : ∀ i : ℕ, m ((A.nat q : ℤ) + 5 + 3 * i) = A.e (A.nat q + 5 + 3 * i) := fun i => by
    rw [← h3]; push_cast; rfl
  have e6 : ∀ i : ℕ, m ((A.nat q : ℤ) + 6 + 3 * i) = A.e (A.nat q + 6 + 3 * i) := fun i => by
    rw [← h3]; push_cast; rfl
  have hk1 : m ((A.nat q : ℤ) + 1) = A.e (A.nat q + 1) := by rw [← h3]; push_cast; rfl
  simp only [Nat.cast_ofNat] at k2 k3
  have hl : ∀ c : ℕ, (do let a ← List.range c; pure (a:ℤ) : List ℤ) =
      (List.range c).map (fun a : ℕ => (a:ℤ)) := by
    intro c; simp only [List.pure_def, List.bind_eq_flatMap]
    induction (List.range c) <;> simp_all
  simp only [hl, List.map_map, Function.comp_def, e0, hk1, k2, k3, e4, e5, e6]

theorem Rep.write {W : ℕ} {m : ℤ → BitVec W} {A : St W} (h : Rep m A) (b : ℕ)
    (Q : IntegerQuery) (Ans : IntegerAnswer) :
    Rep (writeAnswer m (b : ℤ) Q Ans) ⟨A.v, A.a, writeE A.e b Q Ans⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y => ?_, fun s l => ?_, fun p => ?_⟩
  · unfold writeAnswer; rw [if_neg (by unfold vaddr; omega), if_neg (by unfold vaddr; omega), h1]
  · unfold writeAnswer; rw [if_neg (by unfold aaddr; omega), if_neg (by unfold aaddr; omega), h2]
  · show writeAnswer m b Q Ans p = writeE A.e b Q Ans p
    unfold writeAnswer writeE
    have c1 : ((p : ℤ) - b).toNat = p - b := by omega
    have c2 : ((p : ℤ) - b - Q.graph.arcs.length).toNat = p - b - Q.graph.arcs.length := by omega
    by_cases a1 : b ≤ p ∧ p < b + Q.graph.arcs.length
    · rw [if_pos (by omega), if_pos a1, c1]
    · rw [if_neg (by omega), if_neg a1]
      by_cases a2 : b + Q.graph.arcs.length ≤ p ∧ p < b + Q.graph.arcs.length + Q.graph.n
      · rw [if_pos (by omega), if_pos a2, c2]
      · rw [if_neg (by omega), if_neg a2, h3]

inductive HS where
  | skip
  | setc (x : Fin NV) (c : ℤ)
  | mov (x y : Fin NV)
  | add (x y z : Fin NV)
  | sub (x y z : Fin NV)
  | mul (x y z : Fin NV)
  | aget (x : Fin NV) (t : Fin NA) (i : Fin NV)
  | aset (t : Fin NA) (i y : Fin NV)
  | eget (x p : Fin NV)
  | eset (p y : Fin NV)
  | flow (q r : Fin NV)
  | seq (a b : HS)
  | ite (c : Fin NV) (a b : HS)
  | loop (c : Fin NV) (body : HS)

def addrCode (t : Fin NA) (i : Fin NV) : Stmt :=
  .seq (bconst TA 32) (.seq (.op (.mul TA TA (vaddr i)))
    (.seq (bconst TB (-(100 + (t : ℤ)))) (.op (.sub TB TB TA))))

def HS.compile : HS → Stmt
  | .skip => .skip
  | .setc x c => bconst (vaddr x) c
  | .mov x y => .seq (.op (.sub TA TA TA)) (.op (.add (vaddr x) (vaddr y) TA))
  | .add x y z => .op (.add (vaddr x) (vaddr y) (vaddr z))
  | .sub x y z => .op (.sub (vaddr x) (vaddr y) (vaddr z))
  | .mul x y z => .op (.mul (vaddr x) (vaddr y) (vaddr z))
  | .aget x t i => .seq (addrCode t i) (.op (.load (vaddr x) TB))
  | .aset t i y => .seq (addrCode t i) (.op (.store TB (vaddr y)))
  | .eget x p => .op (.load (vaddr x) (vaddr p))
  | .eset p y => .op (.store (vaddr p) (vaddr y))
  | .flow q r => .flow (vaddr q) (vaddr r)
  | .seq a b => .seq a.compile b.compile
  | .ite c a b => .ite (vaddr c) a.compile b.compile
  | .loop c b => .loop (vaddr c) b.compile

def Win (W k : ℕ) : Prop := 100 + 32 * k + 32 ≤ 2 ^ (W - 1)

def cA (t : Fin NA) : ℕ := (addrCode t 0).size + 1

def cC (c : ℤ) : ℕ := (bconst 0 c).size

inductive HExec {W : ℕ} (O : IntegerQuery → IntegerAnswer) :
    HS → St W → ℕ → List IntegerQuery → St W → Prop where
  | skip (A) : HExec O .skip A 0 [] A
  | setc (x c A) : HExec O (.setc x c) A (cC c) [] (A.setv x (BitVec.ofInt W c))
  | mov (x y A) : HExec O (.mov x y) A 2 [] (A.setv x (A.v y))
  | add (x y z A) : HExec O (.add x y z) A 1 [] (A.setv x (A.v y + A.v z))
  | sub (x y z A) : HExec O (.sub x y z) A 1 [] (A.setv x (A.v y - A.v z))
  | mul (x y z A) : HExec O (.mul x y z) A 1 [] (A.setv x (A.v y * A.v z))
  | aget (x t i A) (h0 : 0 ≤ (A.v i).toInt) (hw : Win W (A.nat i)) :
      HExec O (.aget x t i) A (cA t) [] (A.setv x (A.a t (A.nat i)))
  | aset (t i y A) (h0 : 0 ≤ (A.v i).toInt) (hw : Win W (A.nat i)) :
      HExec O (.aset t i y) A (cA t) [] (A.seta t (A.nat i) (A.v y))
  | eget (x p A) (h0 : 0 ≤ (A.v p).toInt) :
      HExec O (.eget x p) A 1 [] (A.setv x (A.e (A.nat p)))
  | eset (p y A) (h0 : 0 ≤ (A.v p).toInt) :
      HExec O (.eset p y) A 1 [] (A.sete (A.nat p) (A.v y))
  | flow (q r A) (hq : 0 ≤ (A.v q).toInt) (hr : 0 ≤ (A.v r).toInt)
      (valid : (readE A.e (A.nat q)).Valid) :
      HExec O (.flow q r) A
        (4 + 4 * (readE A.e (A.nat q)).graph.arcs.length + 2 * (readE A.e (A.nat q)).graph.n)
        [readE A.e (A.nat q)]
        ⟨A.v, A.a, writeE A.e (A.nat r) (readE A.e (A.nat q)) (O (readE A.e (A.nat q)))⟩
  | seq (a b A A1 A2 t1 t2 tr1 tr2) (ha : HExec O a A t1 tr1 A1) (hb : HExec O b A1 t2 tr2 A2) :
      HExec O (.seq a b) A (t1 + t2) (tr1 ++ tr2) A2
  | iteT (c a b A A' t tr) (hc : (A.v c).toInt < 0) (ha : HExec O a A t tr A') :
      HExec O (.ite c a b) A (t + 1) tr A'
  | iteF (c a b A A' t tr) (hc : ¬ (A.v c).toInt < 0) (hb : HExec O b A t tr A') :
      HExec O (.ite c a b) A (t + 5) tr A'
  | loopF (c body A) (hc : ¬ (A.v c).toInt < 0) : HExec O (.loop c body) A 5 [] A
  | loopT (c body A A1 A2 t1 t2 tr1 tr2) (hc : (A.v c).toInt < 0)
      (hb : HExec O body A t1 tr1 A1) (hrest : HExec O (.loop c body) A1 t2 tr2 A2) :
      HExec O (.loop c body) A (t1 + 5 + t2) (tr1 ++ tr2) A2

theorem bconst_size_indep (d d' : ℤ) (c : ℤ) : (bconst d c).size = (bconst d' c).size := by
  have hn : ∀ n : ℕ, (bnat d n).size = (bnat d' n).size := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n with
      | 0 => simp [bnat_zero, Stmt.size]
      | k + 1 =>
        rw [bnat_succ, bnat_succ]
        split_ifs <;> simp [Stmt.size, ih ((k + 1) / 2) (by omega)]
  unfold bconst; split_ifs <;> simp [Stmt.size, hn]

theorem toInt_addr {W : ℕ} (v : BitVec W) (t : Fin NA) (h0 : 0 ≤ v.toInt)
    (hw : Win W v.toInt.toNat) :
    (BitVec.ofInt W (-(100 + (t : ℤ))) - BitVec.ofInt W 32 * v).toInt =
      aaddr t v.toInt.toNat := by
  have hv : v = BitVec.ofInt W v.toInt := by simp
  have e : BitVec.ofInt W (-(100 + (t : ℤ))) - BitVec.ofInt W 32 * v =
      BitVec.ofInt W (aaddr t v.toInt.toNat) := by
    conv_lhs => rw [hv]
    rw [← BitVec.ofInt_mul, sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    congr 1; unfold aaddr; omega
  rw [e, BitVec.toInt_ofInt]
  unfold Win at hw
  have hW : 1 ≤ W := by
    by_contra hc; push Not at hc; interval_cases W; simp at hw
  have hp : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hw' : (100 + 32 * (v.toInt.toNat : ℤ) + 32) ≤ 2 ^ (W - 1) := by exact_mod_cast hw
  unfold aaddr
  have ht' : (t : ℕ) < 32 := t.isLt
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem addrCode_exec {W : ℕ} (O : IntegerQuery → IntegerAnswer) (m : ℤ → BitVec W) (A : St W)
    (h : Rep m A) (t : Fin NA) (i : Fin NV) (h0 : 0 ≤ (A.v i).toInt) (hw : Win W (A.nat i)) :
    ∃ m', Exec hcfg O (addrCode t i) m (addrCode t i).size [] m' ∧ Rep m' A ∧
      (m' TB).toInt = aaddr t (A.nat i) := by
  obtain ⟨m1, E1, v1, o1⟩ := bconst_exec O TA (by decide) (by decide) 32 m
  have E2 := Exec.op (cfg := hcfg) (O := O) (.mul TA TA (vaddr i)) m1
  set m2 := (Op.mul TA TA (vaddr i)).eval m1
  obtain ⟨m3, E3, v3, o3⟩ := bconst_exec O TB (by decide) (by decide) (-(100 + (t : ℤ))) m2
  have E4 := Exec.op (cfg := hcfg) (O := O) (.sub TB TB TA) m3
  have E := Exec.seq _ _ _ _ _ _ _ _ _ E1 (Exec.seq _ _ _ _ _ _ _ _ _ E2
    (Exec.seq _ _ _ _ _ _ _ _ _ E3 E4))
  have hTmpA : Tmp TA := by unfold Tmp TA; decide
  have hTmpB : Tmp TB := by unfold Tmp TB; decide
  have hR1 : Rep m1 A := h.of_eq (fun x hx => by
    apply o1 <;> rintro rfl <;> exact hx (by simp [Tmp, TA, TONE, TN]))
  have hR2 : Rep m2 A := hR1.tmp hTmpA _
  have hR3 : Rep m3 A := hR2.of_eq (fun x hx => by
    apply o3 <;> rintro rfl <;> exact hx (by simp [Tmp, TB, TONE, TN]))
  simp only [List.append_nil] at E
  have hs : (addrCode t i).size = (bconst TA 32).size +
      (1 + ((bconst TB (-(100 + (t : ℤ)))).size + 1)) := by simp [addrCode, Stmt.size]
  refine ⟨_, by rw [hs]; exact E, hR3.tmp hTmpB _, ?_⟩
  simp only [Op.eval, upd_same]
  have a3 : m3 TA = m2 TA := o3 TA (by decide) (by decide) (by decide)
  have a2 : m2 TA = BitVec.ofInt W 32 * A.v i := by
    simp only [m2, Op.eval, upd_same, v1]
    rw [hR1.1]
  rw [v3, a3, a2]
  exact toInt_addr (A.v i) t h0 hw

theorem HExec.sim {W : ℕ} {O : IntegerQuery → IntegerAnswer} {s : HS} {A A' : St W} {t : ℕ}
    {tr : List IntegerQuery} (h : HExec O s A t tr A') :
    ∀ m, Rep m A → ∃ m', Exec hcfg O s.compile m t tr m' ∧ Rep m' A' := by
  induction h with
  | skip A => intro m hm; exact ⟨m, Exec.skip m, hm⟩
  | setc x c A =>
    intro m hm
    obtain ⟨m', E, v, o⟩ := bconst_exec O (vaddr x) (by unfold vaddr TONE; omega)
      (by unfold vaddr TN; omega) c m
    refine ⟨m', by rw [cC, bconst_size_indep 0 (vaddr x)]; exact E, ?_⟩
    have : m' = upd (fun y => if y = TONE ∨ y = TN then m' y else m y) (vaddr x) (BitVec.ofInt W c) := by
      funext y; simp only [upd_eq]
      by_cases hy : y = vaddr x
      · rw [if_pos hy, ← v, hy]
      · rw [if_neg hy]; split_ifs with hh
        · rfl
        · push Not at hh; exact o y hy hh.1 hh.2
    rw [this]
    refine Rep.setv (hm.of_eq (fun y hy => ?_)) x _
    rw [if_neg]; rintro (rfl | rfl) <;> exact hy (by simp [Tmp, TONE, TN])
  | mov x y A =>
    intro m hm
    have E := Exec.seq _ _ _ _ _ _ _ _ _ (Exec.op (cfg := hcfg) (O := O) (.sub TA TA TA) m)
      (Exec.op (cfg := hcfg) (O := O) (.add (vaddr x) (vaddr y) TA) _)
    refine ⟨_, by simpa [HS.compile] using E, ?_⟩
    have hT : Tmp TA := by unfold Tmp TA; decide
    have hm1 := hm.tmp hT ((m TA) - (m TA))
    simp only [Op.eval]
    have : upd m TA (m TA - m TA) (vaddr y) + upd m TA (m TA - m TA) TA = A.v y := by
      rw [upd_same, upd_ne _ _ _ _ (tmp_ne_vaddr hT y).symm, BitVec.sub_self, BitVec.add_zero]
      exact hm.1 y
    rw [this]; exact hm1.setv x _
  | add x y z A =>
    intro m hm; refine ⟨_, Exec.op _ m, ?_⟩
    simp only [Op.eval, hm.1]; exact hm.setv x _
  | sub x y z A =>
    intro m hm; refine ⟨_, Exec.op _ m, ?_⟩
    simp only [Op.eval, hm.1]; exact hm.setv x _
  | mul x y z A =>
    intro m hm; refine ⟨_, Exec.op _ m, ?_⟩
    simp only [Op.eval, hm.1]; exact hm.setv x _
  | aget x t i A h0 hw =>
    intro m hm
    obtain ⟨m1, E1, R1, hb⟩ := addrCode_exec O m A hm t i h0 hw
    have E := Exec.seq _ _ _ _ _ _ _ _ _ E1 (Exec.op (cfg := hcfg) (O := O) (.load (vaddr x) TB) m1)
    refine ⟨_, by rw [cA, show (addrCode t 0).size = (addrCode t i).size by
      simp [addrCode, Stmt.size]]; simpa [HS.compile] using E, ?_⟩
    simp only [Op.eval, hb, R1.2.1]; exact R1.setv x _
  | aset t i y A h0 hw =>
    intro m hm
    obtain ⟨m1, E1, R1, hb⟩ := addrCode_exec O m A hm t i h0 hw
    have E := Exec.seq _ _ _ _ _ _ _ _ _ E1 (Exec.op (cfg := hcfg) (O := O) (.store TB (vaddr y)) m1)
    refine ⟨_, by rw [cA, show (addrCode t 0).size = (addrCode t i).size by
      simp [addrCode, Stmt.size]]; simpa [HS.compile] using E, ?_⟩
    simp only [Op.eval, hb, R1.1]; exact R1.seta t _ _
  | eget x p A h0 =>
    intro m hm; refine ⟨_, Exec.op _ m, ?_⟩
    simp only [Op.eval, hm.1]
    have : m (A.v p).toInt = A.e (A.nat p) := by
      rw [← hm.2.2]; unfold St.nat; congr 1; omega
    rw [this]; exact hm.setv x _
  | eset p y A h0 =>
    intro m hm; refine ⟨_, Exec.op _ m, ?_⟩
    simp only [Op.eval, hm.1]
    have : (A.v p).toInt = ((A.nat p : ℕ) : ℤ) := by unfold St.nat; omega
    rw [this]; exact hm.sete _ _
  | flow q r A hq hr valid =>
    intro m hm
    have hrq := readQuery_rep hm q hq
    have E := Exec.flow (cfg := hcfg) (O := O) (vaddr q) (vaddr r) m (by rw [hrq]; exact valid)
    rw [hrq] at E
    have : (m (vaddr r)).toInt = ((A.nat r : ℕ) : ℤ) := by rw [hm.1]; unfold St.nat; omega
    rw [this] at E
    exact ⟨_, E, hm.write _ _ _⟩
  | seq a b A A1 A2 t1 t2 tr1 tr2 _ _ iha ihb =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := iha m hm
    obtain ⟨m2, E2, R2⟩ := ihb m1 R1
    exact ⟨m2, Exec.seq _ _ _ _ _ _ _ _ _ E1 E2, R2⟩
  | iteT c a b A A' t tr hc _ ih =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ih m hm
    exact ⟨m1, Exec.iteT _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1, R1⟩
  | iteF c a b A A' t tr hc _ ih =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ih m hm
    exact ⟨_, Exec.iteF _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1, R1.jump⟩
  | loopF c body A hc =>
    intro m hm
    exact ⟨_, Exec.loopF _ _ _ (by rw [hm.1]; exact hc), hm.jump⟩
  | loopT c body A A1 A2 t1 t2 tr1 tr2 hc _ _ ihb ihr =>
    intro m hm
    obtain ⟨m1, E1, R1⟩ := ihb m hm
    obtain ⟨m2, E2, R2⟩ := ihr _ R1.jump
    exact ⟨m2, Exec.loopT _ _ _ _ _ _ _ _ _ (by rw [hm.1]; exact hc) E1 E2, R2⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

@[simp] theorem St.setv_v (A : St W) (x : Fin NV) (w : BitVec W) (y : Fin NV) :
    (A.setv x w).v y = if y = x then w else A.v y := by
  simp [St.setv, Function.update_apply]
@[simp] theorem St.setv_a (A : St W) (x : Fin NV) (w : BitVec W) : (A.setv x w).a = A.a := rfl
@[simp] theorem St.setv_e (A : St W) (x : Fin NV) (w : BitVec W) : (A.setv x w).e = A.e := rfl
@[simp] theorem St.seta_v (A : St W) (t : Fin NA) (k : ℕ) (w : BitVec W) : (A.seta t k w).v = A.v := rfl
@[simp] theorem St.seta_e (A : St W) (t : Fin NA) (k : ℕ) (w : BitVec W) : (A.seta t k w).e = A.e := rfl
@[simp] theorem St.seta_a (A : St W) (t : Fin NA) (k : ℕ) (w : BitVec W) (s : Fin NA) (l : ℕ) :
    (A.seta t k w).a s l = if s = t ∧ l = k then w else A.a s l := by
  simp only [St.seta, Function.update_apply]
  by_cases hs : s = t
  · subst hs; by_cases hl : l = k <;> simp [hl]
  · simp [hs]
@[simp] theorem St.sete_v (A : St W) (n : ℕ) (w : BitVec W) : (A.sete n w).v = A.v := rfl
@[simp] theorem St.sete_a (A : St W) (n : ℕ) (w : BitVec W) : (A.sete n w).a = A.a := rfl
@[simp] theorem St.sete_e (A : St W) (n : ℕ) (w : BitVec W) (p : ℕ) :
    (A.sete n w).e p = if p = n then w else A.e p := by
  simp [St.sete, Function.update_apply]

def seqs : List HS → HS
  | [] => .skip
  | s :: r => .seq s (seqs r)

theorem HExec.seq0 {s1 s2 : HS} {A A1 A2 : St W} {t1 t2 : ℕ}
    (h1 : HExec O s1 A t1 [] A1) (h2 : HExec O s2 A1 t2 [] A2) :
    HExec O (.seq s1 s2) A (t1 + t2) [] A2 := by
  simpa using HExec.seq _ _ _ _ _ _ _ _ _ h1 h2

theorem HExec.seqs_cons {s : HS} {r : List HS} {A A1 A2 : St W} {t1 t2 : ℕ}
    (h1 : HExec O s A t1 [] A1) (h2 : HExec O (seqs r) A1 t2 [] A2) :
    HExec O (seqs (s :: r)) A (t1 + t2) [] A2 := HExec.seq0 h1 h2

theorem HExec.seqs_nil (A : St W) : HExec O (seqs []) A 0 [] A := HExec.skip A

def Runs (O : IntegerQuery → IntegerAnswer) (s : HS) (A : St W) (c : ℕ) (Post : St W → Prop) : Prop :=
  ∃ t A', HExec O s A t [] A' ∧ Post A' ∧ t ≤ c

theorem Runs.seq {s1 s2 : HS} {A : St W} {c1 c2 : ℕ} {P1 P2 : St W → Prop}
    (h1 : Runs O s1 A c1 P1) (h2 : ∀ A1, P1 A1 → Runs O s2 A1 c2 P2) :
    Runs O (.seq s1 s2) A (c1 + c2) P2 := by
  obtain ⟨t1, A1, E1, p1, ht1⟩ := h1
  obtain ⟨t2, A2, E2, p2, ht2⟩ := h2 A1 p1
  exact ⟨t1 + t2, A2, HExec.seq0 E1 E2, p2, by omega⟩

theorem Runs.mono {s : HS} {A : St W} {c c' : ℕ} {P P' : St W → Prop}
    (h : Runs O s A c P) (hc : c ≤ c') (hP : ∀ A', P A' → P' A') : Runs O s A c' P' := by
  obtain ⟨t, A', E, p, ht⟩ := h
  exact ⟨t, A', E, hP _ p, by omega⟩

theorem Runs.ite {c : Fin NV} {a b : HS} {A : St W} {ca cb : ℕ} {P : St W → Prop}
    (ha : (A.v c).toInt < 0 → Runs O a A ca P) (hb : ¬ (A.v c).toInt < 0 → Runs O b A cb P) :
    Runs O (.ite c a b) A (max ca cb + 5) P := by
  by_cases hc : (A.v c).toInt < 0
  · obtain ⟨t, A', E, p, ht⟩ := ha hc
    exact ⟨t + 1, A', HExec.iteT _ _ _ _ _ _ _ hc E, p, by omega⟩
  · obtain ⟨t, A', E, p, ht⟩ := hb hc
    exact ⟨t + 5, A', HExec.iteF _ _ _ _ _ _ _ hc E, p, by omega⟩

theorem Runs.prim {s : HS} {A A' : St W} {t : ℕ} (h : HExec O s A t [] A') : Runs O s A t (· = A') :=
  ⟨t, A', h, rfl, le_refl _⟩

theorem Runs.skip (A : St W) : Runs O .skip A 0 (· = A) := Runs.prim (HExec.skip A)

theorem hloop_count (c : Fin NV) (body : HS) (N : ℕ) (cost : ℕ → ℕ)
    (Inv : ℕ → St W → Prop)
    (hc : ∀ k A, k ≤ N → Inv k A → (A.v c).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A, Inv k A → Runs O body A (cost k) (Inv (k + 1))) :
    ∀ A, Inv 0 A → Runs O (.loop c body) A ((∑ k ∈ Finset.range N, (cost k + 5)) + 5) (Inv N) := by
  suffices H : ∀ j k, k + j = N → ∀ A, Inv k A →
      Runs O (.loop c body) A ((∑ i ∈ Finset.Ico k N, (cost i + 5)) + 5) (Inv N) by
    intro A h; simpa using H N 0 (by omega) A h
  intro j
  induction j with
  | zero =>
    intro k hk A h
    have hkN : k = N := by omega
    subst hkN
    refine ⟨5, A, HExec.loopF _ _ _ ?_, h, by simp⟩
    rw [hc k A le_rfl h]; simp
  | succ j ih =>
    intro k hk A h
    have hlt : k < N := by omega
    obtain ⟨t1, A1, E1, p1, ht1⟩ := hstep k hlt A h
    obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (k + 1) (by omega) A1 p1
    refine ⟨t1 + 5 + t2, A2, ?_, p2, ?_⟩
    · have := HExec.loopT (O := O) c body A A1 A2 t1 t2 [] [] (by rw [hc k A hlt.le h]; omega) E1 E2
      simpa using this
    · rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

theorem hloop_count' (c : Fin NV) (body : HS) (N cost : ℕ) (Inv : ℕ → St W → Prop)
    (hc : ∀ k A, k ≤ N → Inv k A → (A.v c).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A, Inv k A → Runs O body A cost (Inv (k + 1))) :
    ∀ A, Inv 0 A → Runs O (.loop c body) A (N * (cost + 5) + 5) (Inv N) := by
  intro A h
  have := hloop_count (O := O) c body N (fun _ => cost) Inv hc hstep A h
  simpa [Finset.sum_const, Finset.card_range] using this

theorem hloop_while (c : Fin NV) (body : HS) (Inv : St W → Prop) (μ : St W → ℕ) (cost : ℕ)
    (hstep : ∀ A, Inv A → (A.v c).toInt < 0 →
      Runs O body A cost (fun A' => Inv A' ∧ μ A' < μ A)) :
    ∀ A, Inv A → Runs O (.loop c body) A (μ A * (cost + 5) + 5)
      (fun A' => Inv A' ∧ ¬ (A'.v c).toInt < 0) := by
  intro A
  induction hm : μ A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro h
    by_cases hc : (A.v c).toInt < 0
    · obtain ⟨t1, A1, E1, ⟨p1, hμ⟩, ht1⟩ := hstep A h hc
      obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (μ A1) (by omega) A1 rfl p1
      refine ⟨t1 + 5 + t2, A2, by simpa using HExec.loopT (O := O) c body A A1 A2 t1 t2 [] [] hc E1 E2,
        p2, ?_⟩
      have : μ A1 * (cost + 5) + 5 ≤ (n - 1) * (cost + 5) + 5 := by
        have : μ A1 ≤ n - 1 := by omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
      have h2 : (n - 1) * (cost + 5) + (cost + 5) = n * (cost + 5) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · exact ⟨5, A, HExec.loopF _ _ _ hc, ⟨h, hc⟩, by omega⟩

def ltS (x y r d : Fin NV) : HS :=
  .ite x (.ite y (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))) (.setc r (-1)))
    (.ite y (.setc r 0) (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))))

def eqS (x y r d u : Fin NV) : HS :=
  .seq (.sub d x y) (.ite d (.setc r 0)
    (.seq (.setc u 0) (.seq (.sub u u d) (.ite u (.setc r 0) (.setc r (-1))))))

def bTrue (W : ℕ) : BitVec W := BitVec.ofInt W (-1)
def bFalse (W : ℕ) : BitVec W := BitVec.ofInt W 0

theorem toInt_sub_same_sign {x y : BitVec W} (h : (x.toInt < 0 ↔ y.toInt < 0)) :
    (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]
  have hx := BitVec.toInt_lt (x := x); have hx' := BitVec.le_toInt (x := x)
  have hy := BitVec.toInt_lt (x := y); have hy' := BitVec.le_toInt (x := y)
  apply Int.bmod_eq_of_le_mul_two
  · rcases W with _ | W
    · simp at hx hx' ⊢; omega
    · have h2 : ((2 ^ (W + 1) : ℕ) : ℤ) = 2 * 2 ^ W := by push_cast; ring
      simp only [Nat.add_sub_cancel] at hx hx' hy hy'
      rw [h2]; by_cases hxx : x.toInt < 0 <;> omega
  · rcases W with _ | W
    · simp at hx hx' ⊢; omega
    · have h2 : ((2 ^ (W + 1) : ℕ) : ℤ) = 2 * 2 ^ W := by push_cast; ring
      simp only [Nat.add_sub_cancel] at hx hx' hy hy'
      rw [h2]; by_cases hxx : x.toInt < 0 <;> omega

theorem Runs.iteT' {c : Fin NV} {a b : HS} {A : St W} {k : ℕ} {P : St W → Prop}
    (hc : (A.v c).toInt < 0) (h : Runs O a A k P) : Runs O (.ite c a b) A (k + 1) P := by
  obtain ⟨t, A', E, p, ht⟩ := h
  exact ⟨t + 1, A', HExec.iteT _ _ _ _ _ _ _ hc E, p, by omega⟩

theorem Runs.iteF' {c : Fin NV} {a b : HS} {A : St W} {k : ℕ} {P : St W → Prop}
    (hc : ¬ (A.v c).toInt < 0) (h : Runs O b A k P) : Runs O (.ite c a b) A (k + 5) P := by
  obtain ⟨t, A', E, p, ht⟩ := h
  exact ⟨t + 5, A', HExec.iteF _ _ _ _ _ _ _ hc E, p, by omega⟩

theorem cC_m1 : cC (-1) = 6 := by decide
theorem cC_0 : cC 0 = 2 := by decide
theorem cC_1 : cC 1 = 4 := by decide
theorem cA_le (t : Fin NA) : cA t ≤ 30 := by revert t; decide

theorem ltS_runs (x y r d : Fin NV) (hrd : r ≠ d) (hdx : d ≠ x) (hdy : d ≠ y) (A : St W) :
    Runs O (ltS x y r d) A 40 (fun A' =>
      A'.v r = (if (A.v x).toInt < (A.v y).toInt then bTrue W else bFalse W) ∧
      (∀ z, z ≠ r → z ≠ d → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e) := by
  set P : St W → Prop := fun A' =>
      A'.v r = (if (A.v x).toInt < (A.v y).toInt then bTrue W else bFalse W) ∧
      (∀ z, z ≠ r → z ≠ d → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e with hP
  have hsub : ((A.v x).toInt < 0 ↔ (A.v y).toInt < 0) →
      Runs O (.seq (.sub d x y) (.ite d (.setc r (-1)) (.setc r 0))) A 20 P := by
    intro hs
    have hd := toInt_sub_same_sign hs
    set A1 := A.setv d (A.v x - A.v y) with hA1
    have hA1d : (A1.v d).toInt = (A.v x).toInt - (A.v y).toInt := by simp [A1, hd]
    by_cases hlt : (A.v x).toInt < (A.v y).toInt
    · refine ⟨1 + (cC (-1) + 1), A1.setv r (BitVec.ofInt W (-1)),
        HExec.seq0 (HExec.sub d x y A) (HExec.iteT _ _ _ _ _ _ _ (by rw [hA1d]; omega)
          (HExec.setc r (-1) A1)), ?_, by norm_num [cC_m1]⟩
      refine ⟨by simp [if_pos hlt, bTrue], fun z hz hz' => by simp [A1, hz, hz'], rfl, rfl⟩
    · refine ⟨1 + (cC 0 + 5), A1.setv r (BitVec.ofInt W 0),
        HExec.seq0 (HExec.sub d x y A) (HExec.iteF _ _ _ _ _ _ _ (by rw [hA1d]; omega)
          (HExec.setc r 0 A1)), ?_, by norm_num [cC_0]⟩
      refine ⟨by simp [if_neg hlt, bFalse], fun z hz hz' => by simp [A1, hz, hz'], rfl, rfl⟩
  unfold ltS
  by_cases hx : (A.v x).toInt < 0 <;> by_cases hy : (A.v y).toInt < 0
  · exact (Runs.iteT' hx (Runs.iteT' hy (hsub (by tauto)))).mono (by omega) (fun _ h => h)
  · refine (Runs.iteT' hx (Runs.iteF' hy (Runs.prim (HExec.setc r (-1) A)))).mono
      (by norm_num [cC_m1]) ?_
    rintro _ rfl
    exact ⟨by simp [if_pos (show (A.v x).toInt < (A.v y).toInt by omega), bTrue],
      fun z hz _ => by simp [hz], rfl, rfl⟩
  · refine (Runs.iteF' hx (Runs.iteT' hy (Runs.prim (HExec.setc r 0 A)))).mono
      (by norm_num [cC_0]) ?_
    rintro _ rfl
    exact ⟨by simp [if_neg (show ¬ (A.v x).toInt < (A.v y).toInt by omega), bFalse],
      fun z hz _ => by simp [hz], rfl, rfl⟩
  · exact (Runs.iteF' hx (Runs.iteF' hy (hsub (by tauto)))).mono (by omega) (fun _ h => h)

theorem bv_eq_of_sub {x y : BitVec W} (h1 : ¬ (x - y).toInt < 0)
    (h2 : ¬ (BitVec.ofInt W 0 - (x - y)).toInt < 0) : x = y := by
  set D := x - y with hD
  have hD0 : D = 0 := by
    by_contra hne
    apply h2
    have hlt : 0 < D.toInt := by
      rcases lt_or_eq_of_le (not_lt.mp h1) with h | h
      · exact h
      · exact absurd (BitVec.toInt_inj.mp (by rw [← h]; simp)) hne
    rw [show BitVec.ofInt W 0 = 0 by simp, zero_sub, BitVec.toInt_neg]
    have hlt2 := BitVec.toInt_lt (x := D)
    rcases W with _ | W
    · simp at hlt hlt2; omega
    · have h2' : (2:ℤ) ^ (W + 1) = 2 * 2 ^ W := by ring
      rw [Int.bmod_eq_of_le_mul_two] <;> simp only [Nat.add_sub_cancel] at hlt2 <;> push_cast <;> omega
  exact sub_eq_zero.mp hD0

theorem eqS_runs (x y r d u : Fin NV) (hrd : r ≠ d) (hru : r ≠ u) (hdu : d ≠ u) (A : St W) :
    Runs O (eqS x y r d u) A 40 (fun A' =>
      A'.v r = (if A.v x = A.v y then bTrue W else bFalse W) ∧
      (∀ z, z ≠ r → z ≠ d → z ≠ u → A'.v z = A.v z) ∧ A'.a = A.a ∧ A'.e = A.e) := by
  unfold eqS
  set A1 := A.setv d (A.v x - A.v y) with hA1
  have hA1d : A1.v d = A.v x - A.v y := by simp [A1]
  by_cases h1 : (A1.v d).toInt < 0
  · have hne : A.v x ≠ A.v y := by
      intro he; rw [hA1d, he, BitVec.sub_self] at h1; simp at h1
    refine ⟨1 + (cC 0 + 1), A1.setv r (BitVec.ofInt W 0),
      HExec.seq0 (HExec.sub d x y A) (HExec.iteT _ _ _ _ _ _ _ h1 (HExec.setc r 0 A1)), ?_,
      by norm_num [cC_0]⟩
    exact ⟨by simp [if_neg hne, bFalse], fun z hz hz' _ => by simp [A1, hz, hz'], rfl, rfl⟩
  · set A2 := A1.setv u (BitVec.ofInt W 0) with hA2
    set A3 := A2.setv u (A2.v u - A2.v d) with hA3
    have hA3u : A3.v u = BitVec.ofInt W 0 - (A.v x - A.v y) := by
      simp [A3, A2, A1, hdu]
    by_cases h2 : (A3.v u).toInt < 0
    · have hne : A.v x ≠ A.v y := by
        intro he; rw [hA3u, he, BitVec.sub_self] at h2; simp at h2
      refine ⟨1 + ((cC 0 + (1 + (cC 0 + 1))) + 5), A3.setv r (BitVec.ofInt W 0),
        HExec.seq0 (HExec.sub d x y A) (HExec.iteF _ _ _ _ _ _ _ h1
          (HExec.seq0 (HExec.setc u 0 A1) (HExec.seq0 (HExec.sub u u d A2)
            (HExec.iteT _ _ _ _ _ _ _ h2 (HExec.setc r 0 A3))))), ?_, by norm_num [cC_0]⟩
      exact ⟨by simp [if_neg hne, bFalse], fun z hz hz' hz'' => by simp [A3, A2, A1, hz, hz', hz''],
        rfl, rfl⟩
    · have he : A.v x = A.v y := bv_eq_of_sub (by rwa [hA1d] at h1) (by rwa [hA3u] at h2)
      refine ⟨1 + ((cC 0 + (1 + (cC (-1) + 5))) + 5), A3.setv r (BitVec.ofInt W (-1)),
        HExec.seq0 (HExec.sub d x y A) (HExec.iteF _ _ _ _ _ _ _ h1
          (HExec.seq0 (HExec.setc u 0 A1) (HExec.seq0 (HExec.sub u u d A2)
            (HExec.iteF _ _ _ _ _ _ _ h2 (HExec.setc r (-1) A3))))), ?_, by norm_num [cC_0, cC_m1]⟩
      exact ⟨by simp [if_pos he, bTrue], fun z hz hz' hz'' => by simp [A3, A2, A1, hz, hz', hz''],
        rfl, rfl⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

structure ISt where
  v : Fin NV → ℤ
  a : Fin NA → ℕ → ℤ
  e : ℕ → ℤ

def ISt.setv (A : ISt) (x : Fin NV) (w : ℤ) : ISt := ⟨Function.update A.v x w, A.a, A.e⟩
def ISt.seta (A : ISt) (t : Fin NA) (k : ℕ) (w : ℤ) : ISt :=
  ⟨A.v, Function.update A.a t (Function.update (A.a t) k w), A.e⟩
def ISt.sete (A : ISt) (n : ℕ) (w : ℤ) : ISt := ⟨A.v, A.a, Function.update A.e n w⟩

@[simp] theorem ISt.setv_v (A : ISt) (x : Fin NV) (w : ℤ) (y : Fin NV) :
    (A.setv x w).v y = if y = x then w else A.v y := by
  simp [ISt.setv, Function.update_apply]
@[simp] theorem ISt.setv_a (A : ISt) (x : Fin NV) (w : ℤ) : (A.setv x w).a = A.a := rfl
@[simp] theorem ISt.setv_e (A : ISt) (x : Fin NV) (w : ℤ) : (A.setv x w).e = A.e := rfl
@[simp] theorem ISt.seta_v (A : ISt) (t : Fin NA) (k : ℕ) (w : ℤ) : (A.seta t k w).v = A.v := rfl
@[simp] theorem ISt.seta_e (A : ISt) (t : Fin NA) (k : ℕ) (w : ℤ) : (A.seta t k w).e = A.e := rfl
@[simp] theorem ISt.seta_a (A : ISt) (t : Fin NA) (k : ℕ) (w : ℤ) (s : Fin NA) (l : ℕ) :
    (A.seta t k w).a s l = if s = t ∧ l = k then w else A.a s l := by
  simp only [ISt.seta, Function.update_apply]
  by_cases hs : s = t
  · subst hs; by_cases hl : l = k <;> simp [hl]
  · simp [hs]
@[simp] theorem ISt.sete_v (A : ISt) (n : ℕ) (w : ℤ) : (A.sete n w).v = A.v := rfl
@[simp] theorem ISt.sete_a (A : ISt) (n : ℕ) (w : ℤ) : (A.sete n w).a = A.a := rfl
@[simp] theorem ISt.sete_e (A : ISt) (n : ℕ) (w : ℤ) (p : ℕ) :
    (A.sete n w).e p = if p = n then w else A.e p := by
  simp [ISt.sete, Function.update_apply]

def IWin (K : ℕ) (i : ℤ) : Prop := 0 ≤ i ∧ 100 + 32 * i + 32 ≤ (K : ℤ)

inductive IExec (K : ℕ) : HS → ISt → ℕ → ISt → Prop where
  | skip (A) : IExec K .skip A 0 A
  | setc (x c A) (h : |c| ≤ (K : ℤ)) : IExec K (.setc x c) A (cC c) (A.setv x c)
  | mov (x y A) : IExec K (.mov x y) A 2 (A.setv x (A.v y))
  | add (x y z A) (h : |A.v y + A.v z| ≤ (K : ℤ)) : IExec K (.add x y z) A 1 (A.setv x (A.v y + A.v z))
  | sub (x y z A) (h : |A.v y - A.v z| ≤ (K : ℤ)) : IExec K (.sub x y z) A 1 (A.setv x (A.v y - A.v z))
  | mul (x y z A) (h : |A.v y * A.v z| ≤ (K : ℤ)) : IExec K (.mul x y z) A 1 (A.setv x (A.v y * A.v z))
  | aget (x t i A) (h : IWin K (A.v i)) :
      IExec K (.aget x t i) A (cA t) (A.setv x (A.a t (A.v i).toNat))
  | aset (t i y A) (h : IWin K (A.v i)) :
      IExec K (.aset t i y) A (cA t) (A.seta t (A.v i).toNat (A.v y))
  | eget (x p A) (h0 : 0 ≤ A.v p) : IExec K (.eget x p) A 1 (A.setv x (A.e (A.v p).toNat))
  | eset (p y A) (h0 : 0 ≤ A.v p) : IExec K (.eset p y) A 1 (A.sete (A.v p).toNat (A.v y))
  | seq (a b A A1 A2 t1 t2) (ha : IExec K a A t1 A1) (hb : IExec K b A1 t2 A2) :
      IExec K (.seq a b) A (t1 + t2) A2
  | iteT (c a b A A' t) (hc : A.v c < 0) (ha : IExec K a A t A') :
      IExec K (.ite c a b) A (t + 1) A'
  | iteF (c a b A A' t) (hc : ¬ A.v c < 0) (hb : IExec K b A t A') :
      IExec K (.ite c a b) A (t + 5) A'
  | loopF (c body A) (hc : ¬ A.v c < 0) : IExec K (.loop c body) A 5 A
  | loopT (c body A A1 A2 t1 t2) (hc : A.v c < 0)
      (hb : IExec K body A t1 A1) (hrest : IExec K (.loop c body) A1 t2 A2) :
      IExec K (.loop c body) A (t1 + 5 + t2) A2

def ISt.Bnd (K : ℕ) (A : ISt) : Prop :=
  (∀ x, |A.v x| ≤ (K : ℤ)) ∧ (∀ t k, |A.a t k| ≤ (K : ℤ)) ∧ ∀ n, |A.e n| ≤ K

def IRel {W : ℕ} (B : St W) (A : ISt) : Prop :=
  (∀ x, B.v x = BitVec.ofInt W (A.v x)) ∧ (∀ t k, B.a t k = BitVec.ofInt W (A.a t k)) ∧
    ∀ n, B.e n = BitVec.ofInt W (A.e n)

theorem IExec.bnd {K : ℕ} {s : HS} {A A' : ISt} {t : ℕ} (h : IExec K s A t A') (hb : A.Bnd K) :
    A'.Bnd K := by
  induction h with
  | skip A => exact hb
  | setc x c A hc =>
    refine ⟨fun y => ?_, hb.2.1, hb.2.2⟩
    simp only [ISt.setv_v]; split_ifs
    · exact hc
    · exact hb.1 y
  | mov x y A =>
    refine ⟨fun z => ?_, hb.2.1, hb.2.2⟩
    simp only [ISt.setv_v]; split_ifs
    · exact hb.1 y
    · exact hb.1 z
  | add x y z A hc | sub x y z A hc | mul x y z A hc =>
    refine ⟨fun w => ?_, hb.2.1, hb.2.2⟩
    simp only [ISt.setv_v]; split_ifs
    · exact hc
    · exact hb.1 w
  | aget x t i A hw =>
    refine ⟨fun w => ?_, hb.2.1, hb.2.2⟩
    simp only [ISt.setv_v]; split_ifs
    · exact hb.2.1 _ _
    · exact hb.1 w
  | aset t i y A hw =>
    refine ⟨hb.1, fun s l => ?_, hb.2.2⟩
    simp only [ISt.seta_a]; split_ifs
    · exact hb.1 y
    · exact hb.2.1 s l
  | eget x p A h0 =>
    refine ⟨fun w => ?_, hb.2.1, hb.2.2⟩
    simp only [ISt.setv_v]; split_ifs
    · exact hb.2.2 _
    · exact hb.1 w
  | eset p y A h0 =>
    refine ⟨hb.1, hb.2.1, fun n => ?_⟩
    simp only [ISt.sete_e]; split_ifs
    · exact hb.1 y
    · exact hb.2.2 n
  | seq a b A A1 A2 t1 t2 _ _ iha ihb => exact ihb (iha hb)
  | iteT c a b A A' t hc _ ih => exact ih hb
  | iteF c a b A A' t hc _ ih => exact ih hb
  | loopF c body A hc => exact hb
  | loopT c body A A1 A2 t1 t2 hc _ _ ihb ihr => exact ihr (ihb hb)

theorem toInt_ofInt_small {W : ℕ} {z : ℤ} {K : ℕ} (hz : |z| ≤ (K : ℤ)) (hK : K < 2 ^ (W - 1)) (hW : 1 ≤ W) :
    (BitVec.ofInt W z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  have hK' : (K : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hK
  rw [abs_le] at hz
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem IExec.sim {W : ℕ} {O : IntegerQuery → IntegerAnswer} {K : ℕ} (hK : K < 2 ^ (W - 1))
    (hW : 1 ≤ W) {s : HS} {A A' : ISt} {t : ℕ} (h : IExec K s A t A') :
    A.Bnd K → ∀ B : St W, IRel B A → ∃ B', HExec O s B t [] B' ∧ IRel B' A' := by
  have toI : ∀ z : ℤ, |z| ≤ (K : ℤ) → (BitVec.ofInt W z).toInt = z := fun z hz =>
    toInt_ofInt_small hz hK hW
  induction h with
  | skip A => intro _ B hB; exact ⟨B, HExec.skip B, hB⟩
  | setc x c A hc =>
    intro _ B hB
    refine ⟨_, HExec.setc x c B, fun y => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rfl
    · exact hB.1 y
  | mov x y A =>
    intro _ B hB
    refine ⟨_, HExec.mov x y B, fun z => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · exact hB.1 y
    · exact hB.1 z
  | add x y z A hc =>
    intro _ B hB
    refine ⟨_, HExec.add x y z B, fun w => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rw [hB.1 y, hB.1 z, BitVec.ofInt_add]
    · exact hB.1 w
  | sub x y z A hc =>
    intro _ B hB
    refine ⟨_, HExec.sub x y z B, fun w => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rw [hB.1 y, hB.1 z, sub_eq_add_neg, sub_eq_add_neg, ← BitVec.ofInt_neg, BitVec.ofInt_add]
    · exact hB.1 w
  | mul x y z A hc =>
    intro _ B hB
    refine ⟨_, HExec.mul x y z B, fun w => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rw [hB.1 y, hB.1 z, BitVec.ofInt_mul]
    · exact hB.1 w
  | aget x t i A hw =>
    intro hb B hB
    have hi : (B.v i).toInt = A.v i := by rw [hB.1 i]; exact toI _ (hb.1 i)
    have hn : B.nat i = (A.v i).toNat := by simp [St.nat, hi]
    have hwin : Win W (B.nat i) := by
      rw [hn]; unfold Win; unfold IWin at hw
      have : (100 + 32 * (A.v i).toNat + 32 : ℤ) ≤ K := by
        rw [Int.toNat_of_nonneg hw.1]; exact hw.2
      have : 100 + 32 * (A.v i).toNat + 32 ≤ K := by exact_mod_cast this
      omega
    refine ⟨_, HExec.aget x t i B (by rw [hi]; exact hw.1) hwin, fun w => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rw [hn]; exact hB.2.1 _ _
    · exact hB.1 w
  | aset t i y A hw =>
    intro hb B hB
    have hi : (B.v i).toInt = A.v i := by rw [hB.1 i]; exact toI _ (hb.1 i)
    have hn : B.nat i = (A.v i).toNat := by simp [St.nat, hi]
    have hwin : Win W (B.nat i) := by
      rw [hn]; unfold Win; unfold IWin at hw
      have : (100 + 32 * (A.v i).toNat + 32 : ℤ) ≤ K := by
        rw [Int.toNat_of_nonneg hw.1]; exact hw.2
      have : 100 + 32 * (A.v i).toNat + 32 ≤ K := by exact_mod_cast this
      omega
    refine ⟨_, HExec.aset t i y B (by rw [hi]; exact hw.1) hwin, hB.1, fun s l => ?_, hB.2.2⟩
    simp only [St.seta_a, ISt.seta_a, hn]; split_ifs
    · exact hB.1 y
    · exact hB.2.1 s l
  | eget x p A h0 =>
    intro hb B hB
    have hi : (B.v p).toInt = A.v p := by rw [hB.1 p]; exact toI _ (hb.1 p)
    have hn : B.nat p = (A.v p).toNat := by simp [St.nat, hi]
    refine ⟨_, HExec.eget x p B (by rw [hi]; exact h0), fun w => ?_, hB.2.1, hB.2.2⟩
    simp only [St.setv_v, ISt.setv_v]; split_ifs
    · rw [hn]; exact hB.2.2 _
    · exact hB.1 w
  | eset p y A h0 =>
    intro hb B hB
    have hi : (B.v p).toInt = A.v p := by rw [hB.1 p]; exact toI _ (hb.1 p)
    have hn : B.nat p = (A.v p).toNat := by simp [St.nat, hi]
    refine ⟨_, HExec.eset p y B (by rw [hi]; exact h0), hB.1, hB.2.1, fun n => ?_⟩
    simp only [St.sete_e, ISt.sete_e, hn]; split_ifs
    · exact hB.1 y
    · exact hB.2.2 n
  | seq a b A A1 A2 t1 t2 ha _ iha ihb =>
    intro hb B hB
    obtain ⟨B1, E1, r1⟩ := iha hb B hB
    obtain ⟨B2, E2, r2⟩ := ihb (ha.bnd hb) B1 r1
    exact ⟨B2, by simpa using HExec.seq _ _ _ _ _ _ _ _ _ E1 E2, r2⟩
  | iteT c a b A A' t hc _ ih =>
    intro hb B hB
    obtain ⟨B1, E1, r1⟩ := ih hb B hB
    have hci : (B.v c).toInt < 0 := by rw [hB.1 c, toI _ (hb.1 c)]; exact hc
    exact ⟨B1, HExec.iteT _ _ _ _ _ _ _ hci E1, r1⟩
  | iteF c a b A A' t hc _ ih =>
    intro hb B hB
    obtain ⟨B1, E1, r1⟩ := ih hb B hB
    have hci : ¬ (B.v c).toInt < 0 := by rw [hB.1 c, toI _ (hb.1 c)]; exact hc
    exact ⟨B1, HExec.iteF _ _ _ _ _ _ _ hci E1, r1⟩
  | loopF c body A hc =>
    intro hb B hB
    have hci : ¬ (B.v c).toInt < 0 := by rw [hB.1 c, toI _ (hb.1 c)]; exact hc
    exact ⟨B, HExec.loopF _ _ _ hci, hB⟩
  | loopT c body A A1 A2 t1 t2 hc hbody _ ihb ihr =>
    intro hb B hB
    have hci : (B.v c).toInt < 0 := by rw [hB.1 c, toI _ (hb.1 c)]; exact hc
    obtain ⟨B1, E1, r1⟩ := ihb hb B hB
    obtain ⟨B2, E2, r2⟩ := ihr (hbody.bnd hb) B1 r1
    exact ⟨B2, by simpa using HExec.loopT _ _ _ _ _ _ _ _ _ hci E1 E2, r2⟩

def IRuns (K : ℕ) (s : HS) (A : ISt) (c : ℕ) (Post : ISt → Prop) : Prop :=
  ∃ t A', IExec K s A t A' ∧ Post A' ∧ t ≤ c

variable {K : ℕ}

theorem IRuns.seq {s1 s2 : HS} {A : ISt} {c1 c2 : ℕ} {P1 P2 : ISt → Prop}
    (h1 : IRuns K s1 A c1 P1) (h2 : ∀ A1, P1 A1 → IRuns K s2 A1 c2 P2) :
    IRuns K (.seq s1 s2) A (c1 + c2) P2 := by
  obtain ⟨t1, A1, E1, p1, ht1⟩ := h1
  obtain ⟨t2, A2, E2, p2, ht2⟩ := h2 A1 p1
  exact ⟨t1 + t2, A2, IExec.seq _ _ _ _ _ _ _ E1 E2, p2, by omega⟩

theorem IRuns.mono {s : HS} {A : ISt} {c c' : ℕ} {P P' : ISt → Prop}
    (h : IRuns K s A c P) (hc : c ≤ c') (hP : ∀ A', P A' → P' A') : IRuns K s A c' P' := by
  obtain ⟨t, A', E, p, ht⟩ := h
  exact ⟨t, A', E, hP _ p, by omega⟩

theorem IRuns.seqs_cons {s : HS} {r : List HS} {A : ISt} {c1 c2 : ℕ} {P1 P2 : ISt → Prop}
    (h1 : IRuns K s A c1 P1) (h2 : ∀ A1, P1 A1 → IRuns K (seqs r) A1 c2 P2) :
    IRuns K (seqs (s :: r)) A (c1 + c2) P2 := IRuns.seq h1 h2

theorem IRuns.seqs_nil (A : ISt) : IRuns K (seqs []) A 0 (· = A) :=
  ⟨0, A, IExec.skip A, rfl, le_refl _⟩

theorem IRuns.ite {c : Fin NV} {a b : HS} {A : ISt} {ca cb : ℕ} {P : ISt → Prop}
    (ha : A.v c < 0 → IRuns K a A ca P) (hb : ¬ A.v c < 0 → IRuns K b A cb P) :
    IRuns K (.ite c a b) A (max ca cb + 5) P := by
  by_cases hc : A.v c < 0
  · obtain ⟨t, A', E, p, ht⟩ := ha hc
    exact ⟨t + 1, A', IExec.iteT _ _ _ _ _ _ hc E, p, by omega⟩
  · obtain ⟨t, A', E, p, ht⟩ := hb hc
    exact ⟨t + 5, A', IExec.iteF _ _ _ _ _ _ hc E, p, by omega⟩

theorem IRuns.skip (A : ISt) : IRuns K .skip A 0 (· = A) := ⟨0, A, IExec.skip A, rfl, le_refl _⟩

theorem IRuns.setc (x : Fin NV) (c : ℤ) (A : ISt) (h : |c| ≤ (K : ℤ)) :
    IRuns K (.setc x c) A (cC c) (· = A.setv x c) := ⟨_, _, IExec.setc x c A h, rfl, le_refl _⟩

theorem IRuns.mov (x y : Fin NV) (A : ISt) : IRuns K (.mov x y) A 2 (· = A.setv x (A.v y)) :=
  ⟨_, _, IExec.mov x y A, rfl, le_refl _⟩

theorem IRuns.add (x y z : Fin NV) (A : ISt) (h : |A.v y + A.v z| ≤ (K : ℤ)) :
    IRuns K (.add x y z) A 1 (· = A.setv x (A.v y + A.v z)) := ⟨_, _, IExec.add x y z A h, rfl, le_refl _⟩

theorem IRuns.sub (x y z : Fin NV) (A : ISt) (h : |A.v y - A.v z| ≤ (K : ℤ)) :
    IRuns K (.sub x y z) A 1 (· = A.setv x (A.v y - A.v z)) := ⟨_, _, IExec.sub x y z A h, rfl, le_refl _⟩

theorem IRuns.mul (x y z : Fin NV) (A : ISt) (h : |A.v y * A.v z| ≤ (K : ℤ)) :
    IRuns K (.mul x y z) A 1 (· = A.setv x (A.v y * A.v z)) := ⟨_, _, IExec.mul x y z A h, rfl, le_refl _⟩

theorem IRuns.aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : ISt) (h : IWin K (A.v i)) :
    IRuns K (.aget x t i) A 30 (· = A.setv x (A.a t (A.v i).toNat)) :=
  ⟨_, _, IExec.aget x t i A h, rfl, cA_le t⟩

theorem IRuns.aset (t : Fin NA) (i y : Fin NV) (A : ISt) (h : IWin K (A.v i)) :
    IRuns K (.aset t i y) A 30 (· = A.seta t (A.v i).toNat (A.v y)) :=
  ⟨_, _, IExec.aset t i y A h, rfl, cA_le t⟩

theorem IRuns.eget (x p : Fin NV) (A : ISt) (h : 0 ≤ A.v p) :
    IRuns K (.eget x p) A 1 (· = A.setv x (A.e (A.v p).toNat)) := ⟨_, _, IExec.eget x p A h, rfl, le_refl _⟩

theorem IRuns.eset (p y : Fin NV) (A : ISt) (h : 0 ≤ A.v p) :
    IRuns K (.eset p y) A 1 (· = A.sete (A.v p).toNat (A.v y)) := ⟨_, _, IExec.eset p y A h, rfl, le_refl _⟩

theorem iloop_count (c : Fin NV) (body : HS) (N : ℕ) (cost : ℕ → ℕ)
    (Inv : ℕ → ISt → Prop)
    (hc : ∀ k A, k ≤ N → Inv k A → A.v c = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A, Inv k A → IRuns K body A (cost k) (Inv (k + 1))) :
    ∀ A, Inv 0 A → IRuns K (.loop c body) A ((∑ k ∈ Finset.range N, (cost k + 5)) + 5) (Inv N) := by
  suffices H : ∀ j k, k + j = N → ∀ A, Inv k A →
      IRuns K (.loop c body) A ((∑ i ∈ Finset.Ico k N, (cost i + 5)) + 5) (Inv N) by
    intro A h; simpa using H N 0 (by omega) A h
  intro j
  induction j with
  | zero =>
    intro k hk A h
    have hkN : k = N := by omega
    subst hkN
    refine ⟨5, A, IExec.loopF _ _ _ ?_, h, by simp⟩
    rw [hc k A le_rfl h]; simp
  | succ j ih =>
    intro k hk A h
    have hlt : k < N := by omega
    obtain ⟨t1, A1, E1, p1, ht1⟩ := hstep k hlt A h
    obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (k + 1) (by omega) A1 p1
    refine ⟨t1 + 5 + t2, A2, IExec.loopT c body A A1 A2 t1 t2 (by rw [hc k A hlt.le h]; omega) E1 E2,
      p2, ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]; omega

theorem iloop_count' (c : Fin NV) (body : HS) (N cost : ℕ) (Inv : ℕ → ISt → Prop)
    (hc : ∀ k A, k ≤ N → Inv k A → A.v c = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ A, Inv k A → IRuns K body A cost (Inv (k + 1))) :
    ∀ A, Inv 0 A → IRuns K (.loop c body) A (N * (cost + 5) + 5) (Inv N) := by
  intro A h
  have := iloop_count (K := K) c body N (fun _ => cost) Inv hc hstep A h
  simpa [Finset.sum_const, Finset.card_range] using this

theorem iloop_while (c : Fin NV) (body : HS) (Inv : ISt → Prop) (μ : ISt → ℕ) (cost : ℕ)
    (hstep : ∀ A, Inv A → A.v c < 0 → IRuns K body A cost (fun A' => Inv A' ∧ μ A' < μ A)) :
    ∀ A, Inv A → IRuns K (.loop c body) A (μ A * (cost + 5) + 5)
      (fun A' => Inv A' ∧ ¬ A'.v c < 0) := by
  intro A
  induction hm : μ A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro h
    by_cases hc : A.v c < 0
    · obtain ⟨t1, A1, E1, ⟨p1, hμ⟩, ht1⟩ := hstep A h hc
      obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (μ A1) (by omega) A1 rfl p1
      refine ⟨t1 + 5 + t2, A2, IExec.loopT c body A A1 A2 t1 t2 hc E1 E2, p2, ?_⟩
      have : μ A1 * (cost + 5) + 5 ≤ (n - 1) * (cost + 5) + 5 := by
        have : μ A1 ≤ n - 1 := by omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
      have h2 : (n - 1) * (cost + 5) + (cost + 5) = n * (cost + 5) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · exact ⟨5, A, IExec.loopF _ _ _ hc, ⟨h, hc⟩, by omega⟩

theorem iloop_pot (c : Fin NV) (body : HS) (Inv : ISt → Prop) (μ : ISt → ℕ)
    (hstep : ∀ A, Inv A → A.v c < 0 →
      ∃ k, IRuns K body A k (fun A' => Inv A' ∧ μ A' + k + 5 ≤ μ A)) :
    ∀ A, Inv A → IRuns K (.loop c body) A (μ A + 5) (fun A' => Inv A' ∧ ¬ A'.v c < 0) := by
  intro A
  induction hm : μ A using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    intro h
    by_cases hc : A.v c < 0
    · obtain ⟨k, t1, A1, E1, ⟨p1, hμ⟩, ht1⟩ := hstep A h hc
      obtain ⟨t2, A2, E2, p2, ht2⟩ := ih (μ A1) (by omega) A1 rfl p1
      exact ⟨t1 + 5 + t2, A2, IExec.loopT c body A A1 A2 t1 t2 hc E1 E2, p2, by omega⟩
    · exact ⟨5, A, IExec.loopF _ _ _ hc, ⟨h, hc⟩, by omega⟩

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def hfor (i c lim one : Fin NV) (body : HS) : HS :=
  seqs [.setc i 0, .setc c 0, .sub c c lim,
        .loop c (seqs [body, .add i i one, .add c c one])]

def ltI (x y r d : Fin NV) : HS := seqs [.sub d x y, .ite d (.setc r (-1)) (.setc r 0)]

def eqI (x y r d : Fin NV) : HS :=
  seqs [.sub d x y, .ite d (.setc r 0) (.seq (.sub d y x) (.ite d (.setc r 0) (.setc r (-1))))]

variable {K : ℕ}

theorem K_ge_one_of {c : ℤ} (h : |c| ≤ (K : ℤ)) (hc : c ≠ 0) : 1 ≤ K := by
  have : 0 < |c| := abs_pos.mpr hc
  omega

theorem ifor_runs (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (body : HS) (N : ℕ) (cost : ℕ → ℕ) (Inv : ℕ → ISt → Prop) (A : ISt)
    (hN : A.v lim = N) (hone : A.v one = 1) (hoi : one ≠ i) (hoc : one ≠ c) (hK : N + 1 ≤ K)
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k → B.v c = (k : ℤ) - N → B.v one = 1 →
      IRuns K body B (cost k)
        (fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)) :
    IRuns K (hfor i c lim one body) A ((∑ k ∈ Finset.range N, (cost k + 7)) + 10) (Inv N) := by
  unfold hfor
  let Inv' : ℕ → ISt → Prop := fun k B =>
    Inv k B ∧ B.v i = k ∧ B.v c = (k : ℤ) - N ∧ B.v one = 1
  have hbody : ∀ k, k < N → ∀ B, Inv' k B →
      IRuns K (seqs [body, .add i i one, .add c c one]) B (cost k + 2) (Inv' (k + 1)) := by
    intro k hk B hB
    obtain ⟨hI, hi, hc, ho⟩ := hB
    refine IRuns.seqs_cons (c1 := cost k) (c2 := 2)
      (P1 := fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)
      (hstep k hk B hI hi hc ho) ?_
    intro B1 h1
    obtain ⟨h1I, h1i, h1c, h1o⟩ := h1
    have ha1 : |B1.v i + B1.v one| ≤ (K : ℤ) := by
      rw [h1i, h1o, abs_le]; constructor <;> omega
    refine IRuns.seqs_cons (c1 := 1) (c2 := 1) (P1 := (· = B1.setv i (B1.v i + B1.v one)))
      (IRuns.add i i one B1 ha1) ?_
    intro B2 e2
    subst e2
    have ha2 : |(B1.setv i (B1.v i + B1.v one)).v c + (B1.setv i (B1.v i + B1.v one)).v one|
        ≤ (K : ℤ) := by
      simp only [ISt.setv_v, if_neg (Ne.symm hic), if_neg hoi, h1c, h1o]
      rw [abs_le]; constructor <;> omega
    refine IRuns.seqs_cons (c1 := 1) (c2 := 0) (P1 := (· = _)) (IRuns.add c c one _ ha2) ?_
    intro B3 e3
    subst e3
    refine (IRuns.seqs_nil _).mono (le_refl _) (fun B4 e4 => ?_)
    subst e4
    refine ⟨(hInv _ _ _ (hInv _ _ _ h1I).1).2, ?_, ?_, ?_⟩
    · simp only [ISt.setv_v, if_neg hic, if_true, h1i, h1o]; push_cast; ring
    · simp only [ISt.setv_v, if_true, if_neg (Ne.symm hic), if_neg hoi, h1c, h1o]; push_cast; ring
    · simp only [ISt.setv_v, if_neg hoc, if_neg hoi, h1o]
  have hloop := iloop_count (K := K) c (seqs [body, .add i i one, .add c c one]) N
    (fun k => cost k + 2) Inv' (fun k B _ h => h.2.2.1) hbody
  have hK0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  let A1 := A.setv i 0
  let A2 := A1.setv c 0
  let A3 := A2.setv c (A2.v c - A2.v lim)
  have hI3 : Inv' 0 A3 := by
    refine ⟨(hInv _ _ _ (hInv _ _ _ (hInv _ _ _ h0).1).2).2, ?_, ?_, ?_⟩
    · simp [A3, A2, A1, ISt.setv_v, if_neg hic]
    · simp only [A3, A2, A1, ISt.setv_v, if_true, if_neg hlc, if_neg hli, hN]; simp
    · simp only [A3, A2, A1, ISt.setv_v, if_neg hoc, if_neg hoi, hone]
  have hs3 : |A2.v c - A2.v lim| ≤ (K : ℤ) := by
    simp only [A2, A1, ISt.setv_v, if_true, if_neg hlc, if_neg hli, hN]
    rw [abs_le]; constructor <;> omega
  have e : (∑ k ∈ Finset.range N, (cost k + 7)) + 10 =
      cC 0 + (cC 0 + (1 + (((∑ k ∈ Finset.range N, (cost k + 2 + 5)) + 5) + 0))) := by
    have hs : (∑ k ∈ Finset.range N, (cost k + 2 + 5)) = ∑ k ∈ Finset.range N, (cost k + 7) :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    rw [cC_0, hs]; omega
  rw [e]
  refine IRuns.seqs_cons (P1 := (· = A1)) (IRuns.setc i 0 A hK0) ?_
  intro B1 e1; subst e1
  refine IRuns.seqs_cons (P1 := (· = A2)) (IRuns.setc c 0 _ hK0) ?_
  intro B2 e2; subst e2
  refine IRuns.seqs_cons (P1 := (· = A3)) (IRuns.sub c c lim _ hs3) ?_
  intro B3 e3; subst e3
  refine IRuns.seqs_cons (P1 := Inv' N) (hloop _ hI3) ?_
  intro B4 h4
  exact (IRuns.seqs_nil _).mono (le_refl _) (fun B5 e5 => e5 ▸ h4.1)

theorem ifor_runs_le (i c lim one : Fin NV) (hic : i ≠ c) (hli : lim ≠ i) (hlc : lim ≠ c)
    (body : HS) (N : ℕ) (cost : ℕ) (Inv : ℕ → ISt → Prop) (A : ISt)
    (hN : A.v lim = N) (hone : A.v one = 1) (hoi : one ≠ i) (hoc : one ≠ c) (hK : N + 1 ≤ K)
    (hInv : ∀ k B w, Inv k B → Inv k (B.setv i w) ∧ Inv k (B.setv c w))
    (h0 : Inv 0 A)
    (hstep : ∀ k, k < N → ∀ B, Inv k B → B.v i = k → B.v c = (k : ℤ) - N → B.v one = 1 →
      IRuns K body B cost
        (fun B' => Inv (k + 1) B' ∧ B'.v i = k ∧ B'.v c = (k : ℤ) - N ∧ B'.v one = 1)) :
    IRuns K (hfor i c lim one body) A (N * (cost + 7) + 10) (Inv N) := by
  have := ifor_runs (K := K) i c lim one hic hli hlc body N (fun _ => cost) Inv A hN hone hoi hoc hK
    hInv h0 hstep
  simpa [Finset.sum_const, Finset.card_range] using this

def VOnly (ws : List (Fin NV)) (A B : ISt) : Prop :=
  B.a = A.a ∧ B.e = A.e ∧ ∀ z, z ∉ ws → B.v z = A.v z

theorem ltI_runs (x y r d : Fin NV) (A : ISt) (h : |A.v x - A.v y| ≤ (K : ℤ)) (hK : 6 ≤ K) :
    IRuns K (ltI x y r d) A 20
      (fun B => B.v r = (if A.v x < A.v y then -1 else 0) ∧ VOnly [r, d] A B) := by
  unfold ltI
  have h1 : |(-1 : ℤ)| ≤ (K : ℤ) := by simp; omega
  have h0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  let A1 := A.setv d (A.v x - A.v y)
  refine IRuns.seqs_cons (c1 := 1) (c2 := 19) (P1 := (· = A1)) (IRuns.sub d x y A h) ?_
  intro B1 e1; subst e1
  have hd : A1.v d = A.v x - A.v y := by simp [A1]
  refine IRuns.seqs_cons (c1 := 19) (c2 := 0)
    (P1 := fun B => B.v r = (if A.v x < A.v y then -1 else 0) ∧ VOnly [r, d] A B) ?_ ?_
  · refine (IRuns.ite (ca := cC (-1)) (cb := cC 0)
      (fun hc => (IRuns.setc r (-1) _ h1).mono (le_refl _) (fun B e => ?_))
      (fun hc => (IRuns.setc r 0 _ h0).mono (le_refl _) (fun B e => ?_))).mono
      (by rw [cC_m1, cC_0]; omega) (fun B hB => hB)
    · subst e; rw [hd] at hc
      refine ⟨by simp only [ISt.setv_v, if_true, if_pos (show A.v x < A.v y by omega)], rfl, rfl, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      simp [A1, ISt.setv_v, hz.1, hz.2]
    · subst e; rw [hd] at hc
      refine ⟨by simp only [ISt.setv_v, if_true, if_neg (show ¬ A.v x < A.v y by omega)], rfl, rfl, fun z hz => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
      simp [A1, ISt.setv_v, hz.1, hz.2]
  · intro B hB; exact (IRuns.seqs_nil _).mono (le_refl _) (fun B' e => e ▸ hB)

theorem eqI_runs (x y r d : Fin NV) (hxd : x ≠ d) (hyd : y ≠ d) (A : ISt)
    (h : |A.v x - A.v y| ≤ (K : ℤ)) (hK : 6 ≤ K) :
    IRuns K (eqI x y r d) A 40
      (fun B => B.v r = (if A.v x = A.v y then -1 else 0) ∧ VOnly [r, d] A B) := by
  unfold eqI
  have h1 : |(-1 : ℤ)| ≤ (K : ℤ) := by simp; omega
  have h0 : |(0 : ℤ)| ≤ (K : ℤ) := by simp
  have h' : |A.v y - A.v x| ≤ (K : ℤ) := by rw [abs_sub_comm]; exact h
  let A1 := A.setv d (A.v x - A.v y)
  refine IRuns.seqs_cons (c1 := 1) (c2 := 39) (P1 := (· = A1)) (IRuns.sub d x y A h) ?_
  intro B1 e1; subst e1
  have hd : A1.v d = A.v x - A.v y := by simp [A1]
  have fr : ∀ (B : ISt) (w1 w2 : ℤ), B = (A1.setv d w1).setv r w2 ∨ B = A1.setv r w2 →
      VOnly [r, d] A B := by
    intro B w1 w2 hB
    rcases hB with rfl | rfl <;> refine ⟨rfl, rfl, fun z hz => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz <;>
      simp [A1, ISt.setv_v, hz.1, hz.2]
  refine IRuns.seqs_cons (c1 := 39) (c2 := 0)
    (P1 := fun B => B.v r = (if A.v x = A.v y then -1 else 0) ∧ VOnly [r, d] A B) ?_ ?_
  · refine (IRuns.ite (ca := cC 0) (cb := 1 + (max (cC 0) (cC (-1)) + 5))
      (fun hc => (IRuns.setc r 0 _ h0).mono (le_refl _) (fun B e => ?_)) (fun hc => ?_)).mono
      (by rw [cC_m1, cC_0]; omega) (fun B hB => hB)
    · subst e; rw [hd] at hc
      exact ⟨by simp only [ISt.setv_v, if_true, if_neg (show ¬ A.v x = A.v y by omega)], fr _ 0 0 (Or.inr rfl)⟩
    · rw [hd] at hc
      let A2 := A1.setv d (A1.v y - A1.v x)
      refine IRuns.seq (c1 := 1) (P1 := (· = A2)) (IRuns.sub d y x A1 (by simpa [A1, hxd, hyd] using h')) ?_
      intro B2 e2; subst e2
      have hd2 : A2.v d = A.v y - A.v x := by simp [A2, A1, hxd, hyd]
      refine IRuns.ite (fun hc2 => (IRuns.setc r 0 _ h0).mono (le_refl _) (fun B e => ?_))
        (fun hc2 => (IRuns.setc r (-1) _ h1).mono (le_refl _) (fun B e => ?_))
      · subst e; rw [hd2] at hc2
        exact ⟨by simp only [ISt.setv_v, if_true, if_neg (show ¬ A.v x = A.v y by omega)], fr _ _ 0 (Or.inl rfl)⟩
      · subst e; rw [hd2] at hc2
        exact ⟨by simp only [ISt.setv_v, if_true, if_pos (show A.v x = A.v y by omega)], fr _ _ (-1) (Or.inl rfl)⟩
  · intro B hB; exact (IRuns.seqs_nil _).mono (le_refl _) (fun B' e => e ▸ hB)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def aT : Fin NA := 0
def aH : Fin NA := 1
def aC : Fin NA := 2
def aB : Fin NA := 3
def aOS : Fin NA := 4
def aOA : Fin NA := 5
def aPart : Fin NA := 6
def aCard : Fin NA := 7
def aGP : Fin NA := 8
def aPO : Fin NA := 9
def aEF : Fin NA := 10
def aET : Fin NA := 11
def aEW : Fin NA := 12
def aRU : Fin NA := 13
def aRC : Fin NA := 14
def aRW : Fin NA := 15
def aFlag : Fin NA := 16
def aQS : Fin NA := 17
def aQA : Fin NA := 18
def aRS : Fin NA := 19
def aRA : Fin NA := 20
def aComp : Fin NA := 21
def aCol : Fin NA := 22
def aStk : Fin NA := 23
def aPtr : Fin NA := 24
def aFin : Fin NA := 25
def aAcc : Fin NA := 26
def aTch : Fin NA := 27
def aTmp : Fin NA := 28
def aX1 : Fin NA := 29
def aX2 : Fin NA := 30
def aX3 : Fin NA := 31

def vN : Fin NV := 40
def vM : Fin NV := 41
def vR : Fin NV := 42
def vD : Fin NV := 43
def vT : Fin NV := 44
def vLN : Fin NV := 45
def vLD : Fin NV := 46
def vTH : Fin NV := 47
def vONE : Fin NV := 48
def vNS : Fin NV := 49
def vNE : Fin NV := 50
def vNR : Fin NV := 51
def vGO : Fin NV := 52
def vL : Fin NV := 53
def vNP1 : Fin NV := 54

def Fr (vs : List (Fin NV)) (as : List (Fin NA)) (A B : ISt) : Prop :=
  (∀ x, x ∉ vs → B.v x = A.v x) ∧ (∀ t, t ∉ as → B.a t = A.a t) ∧ B.e = A.e

def scratchV (k : ℕ) : List (Fin NV) := (List.finRange NV).filter (fun x => x.val < k)

def Room (K N : ℕ) : Prop := 100 + 32 * N + 64 ≤ K

def CSRSpec (csr : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → Fin NV → HS) : Prop :=
  ∀ (K : ℕ) (key st ord tmp : Fin NA) (vn vk : Fin NV),
    [key, st, ord, tmp].Nodup → 8 ≤ vn.val → 8 ≤ vk.val →
    ∀ (A : ISt) (N Kk : ℕ) (kf : ℕ → ℕ), A.v vn = N → A.v vk = Kk → A.v vONE = 1 →
      (∀ i < N, A.a key i = kf i ∧ kf i < Kk) → Room K (N + Kk + 2) →
      IRuns K (csr key st ord tmp vn vk) A (500 * (N + Kk + 1))
        (fun B => Fr (scratchV 8) [st, ord, tmp] A B ∧
          (∀ c ≤ Kk, B.a st c = (((List.range N).filter (fun i => kf i < c)).length : ℤ)) ∧
          ∀ c < Kk, (List.range' (B.a st c).toNat ((B.a st (c + 1)).toNat - (B.a st c).toNat)).map
            (fun j => (B.a ord j).toNat) = (List.range N).filter (fun i => kf i = c))

section Math

variable (n m : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop)

def wsum (p : ℕ → ℕ) (u y : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if T j = u ∧ p (H j) = y then Cp j else 0

def RepMap (p : ℕ → ℕ) : Prop := ∀ v < n, p v < n ∧ p (p v) = p v

def IsRep (p : ℕ → ℕ) (x : ℕ) : Prop := x < n ∧ p x = x

def bcard (p : ℕ → ℕ) (x : ℕ) : ℕ := ((Finset.range n).filter (fun v => p v = x)).card

def QE (p : ℕ → ℕ) (x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ u < n, p u = x ∧ thr (wsum m T H Cp p u y)

def MR (p : ℕ → ℕ) (x y : ℕ) : Prop :=
  Relation.ReflTransGen (QE n m T H Cp thr p) x y ∧ Relation.ReflTransGen (QE n m T H Cp thr p) y x

def Heavy (p : ℕ → ℕ) (x h : ℕ) : Prop :=
  IsRep n p h ∧ MR n m T H Cp thr p x h ∧
    ∀ y, IsRep n p y → MR n m T H Cp thr p x y →
      bcard n p y < bcard n p h ∨ (bcard n p y = bcard n p h ∧ h ≤ y)

def MergeMap (p p' : ℕ → ℕ) : Prop := ∀ v < n, Heavy n m T H Cp thr p (p v) (p' v)

def GenuineAt (p : ℕ → ℕ) (x : ℕ) : Prop :=
  ∃ y, IsRep n p y ∧ y ≠ x ∧ MR n m T H Cp thr p x y

def SourceAt (p : ℕ → ℕ) (x : ℕ) : Prop :=
  ∀ y z, IsRep n p y → IsRep n p z → MR n m T H Cp thr p x z → QE n m T H Cp thr p y z →
    MR n m T H Cp thr p x y

noncomputable def newSrc (p : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun h => IsRep n p h ∧ Heavy n m T H Cp thr p h h ∧
    GenuineAt n m T H Cp thr p h ∧ SourceAt n m T H Cp thr p h)

def JoinParents (p p' : ℕ → ℕ) (gp : ℕ → ℤ) : Prop :=
  ∃ (par dep : ℕ → ℕ), ∀ x, IsRep n p x → p' x ≠ x →
    ∃ u < n, gp x = u ∧ p u = par x ∧ IsRep n p (par x) ∧ par x ≠ x ∧
      MR n m T H Cp thr p x (par x) ∧ thr (wsum m T H Cp p u x) ∧
      (p' (par x) = par x ∨ dep (par x) < dep x) ∧ (p' (par x) ≠ par x → dep (par x) < dep x)

def RecordsOK (p : ℕ → ℕ) (NR : ℕ) (ru rc rw : ℕ → ℕ) : Prop :=
  ((List.range NR).map (fun i => (ru i, rc i))).Nodup ∧
  (∀ i < NR, rw i = wsum m T H Cp p (ru i) (rc i)) ∧
  ∀ u y, (u < n ∧ IsRep n p y ∧ y ≠ p u ∧ 0 < wsum m T H Cp p u y) ↔ ∃ i < NR, ru i = u ∧ rc i = y

end Math

structure ArcsIn (A : ISt) (n m d LN LD : ℕ) (T H Cp : ℕ → ℕ) : Prop where
  vn : A.v vN = n
  vm : A.v vM = m
  vd : A.v vD = d
  vth : A.v vTH = 4 * d * LD
  vln : A.v vLN = LN
  vone : A.v vONE = 1
  vnp1 : A.v vNP1 = n + 1
  arcs : ∀ j < m, A.a aT j = T j ∧ A.a aH j = H j ∧ A.a aC j = Cp j ∧ T j < n ∧ H j < n
  csr : (∀ c ≤ n, A.a aOS c = (((List.range m).filter (fun i => T i < c)).length : ℤ)) ∧
    ∀ c < n, (List.range' (A.a aOS c).toNat ((A.a aOS (c + 1)).toNat - (A.a aOS c).toNat)).map
      (fun j => (A.a aOA j).toNat) = (List.range m).filter (fun i => T i = c)

def thrOf (LN LD d : ℕ) (w : ℕ) : Prop := (LN : ℤ) < 4 * d * LD * w

def RoundRoom (K n m d LN LD : ℕ) (Cp : ℕ → ℕ) : Prop :=
  Room K (8 * (n + m) + 16) ∧
    LN + 4 * d * LD * (∑ j ∈ Finset.range m, Cp j) + (n + 1) * (∑ j ∈ Finset.range m, Cp j + 1) +
      8 * (n + m) + 16 ≤ K

def roundArrs : List (Fin NA) :=
  [aPart, aCard, aGP, aPO, aEF, aET, aEW, aRU, aRC, aRW, aFlag, aQS, aQA, aRS, aRA, aComp, aCol,
   aStk, aPtr, aFin, aAcc, aTch, aTmp, aX1, aX2, aX3]

def RoundSpec (round : HS) : Prop :=
  ∀ (K n m d LN LD : ℕ) (T H Cp : ℕ → ℕ) (A : ISt) (p : ℕ → ℕ),
    ArcsIn A n m d LN LD T H Cp → RoundRoom K n m d LN LD Cp → 1 ≤ d → 1 ≤ n → RepMap n p →
    (∀ v < n, A.a aPart v = p v) → (∀ x < n, p x = x → A.a aCard x = bcard n p x) →
    IRuns K round A (20000 * (n + m + 1))
      (fun B => Fr ((scratchV 40) ++ [vNS, vNE, vNR]) roundArrs A B ∧
        ∃ p' : ℕ → ℕ, RepMap n p' ∧ MergeMap n m T H Cp (thrOf LN LD d) p p' ∧
          (∀ v < n, B.a aPart v = p' v) ∧ (∀ v < n, B.a aPO v = p v) ∧
          (∀ x < n, p' x = x → B.a aCard x = bcard n p' x) ∧
          JoinParents n m T H Cp (thrOf LN LD d) p p' (B.a aGP) ∧
          (∀ x < n, ¬ (IsRep n p x ∧ p' x ≠ x) → B.a aGP x = A.a aGP x) ∧
          B.v vNS = ((newSrc n m T H Cp (thrOf LN LD d) p).card : ℤ) ∧
          ((Finset.range n).filter (fun x => p' x = x)).card +
            (newSrc n m T H Cp (thrOf LN LD d) p).card ≤
            ((Finset.range n).filter (fun x => p x = x)).card ∧

          (∃ NR : ℕ, B.v vNR = NR ∧ NR ≤ m ∧
            RecordsOK n m T H Cp p NR (fun i => (B.a aRU i).toNat) (fun i => (B.a aRC i).toNat)
              (fun i => (B.a aRW i).toNat) ∧
            ∀ i < NR, 0 ≤ B.a aRU i ∧ 0 ≤ B.a aRC i ∧ 0 ≤ B.a aRW i) ∧
          (∀ x < n, p' x = x → (B.a aFlag x = 0 ∨ B.a aFlag x = 1) ∧
            (B.a aFlag x = 0 ↔ SourceAt n m T H Cp (thrOf LN LD d) p x)))

def SCCSpec (scc : HS) : Prop :=
  ∀ (K n NE : ℕ) (A : ISt) (isNode : ℕ → Prop) (ef et : ℕ → ℕ),
    A.v vN = n → A.v vNE = NE → A.v vONE = 1 → Room K (4 * (n + NE) + 8) →
    (∀ x < n, (A.a aPart x = x ↔ isNode x)) →
    (∀ i < NE, A.a aEF i = ef i ∧ A.a aET i = et i ∧ ef i < n ∧ et i < n ∧ isNode (ef i) ∧
      isNode (et i)) →
    (∀ c ≤ n, A.a aQS c = (((List.range NE).filter (fun i => ef i < c)).length : ℤ)) →
    (∀ c < n, (List.range' (A.a aQS c).toNat ((A.a aQS (c + 1)).toNat - (A.a aQS c).toNat)).map
      (fun j => (A.a aQA j).toNat) = (List.range NE).filter (fun i => ef i = c)) →
    (∀ c ≤ n, A.a aRS c = (((List.range NE).filter (fun i => et i < c)).length : ℤ)) →
    (∀ c < n, (List.range' (A.a aRS c).toNat ((A.a aRS (c + 1)).toNat - (A.a aRS c).toNat)).map
      (fun j => (A.a aRA j).toNat) = (List.range NE).filter (fun i => et i = c)) →
    IRuns K scc A (5000 * (n + NE + 1))
      (fun B => Fr ((scratchV 20).filter (fun x => 8 ≤ x.val)) [aComp, aCol, aStk, aPtr, aFin] A B ∧
        let E : ℕ → ℕ → Prop := fun x y => ∃ i < NE, ef i = x ∧ et i = y
        ∀ x < n, isNode x →
          (∃ c : ℕ, B.a aComp x = c ∧ c < n ∧ isNode c ∧
            Relation.ReflTransGen E x c ∧ Relation.ReflTransGen E c x) ∧
          ∀ y < n, isNode y →
            (B.a aComp x = B.a aComp y ↔ Relation.ReflTransGen E x y ∧ Relation.ReflTransGen E y x))

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def SortSpec (sort : Fin NA → Fin NA → Fin NA → Fin NA → Fin NV → HS) : Prop :=
  ∀ (K : ℕ) (kk pm s1 s2 : Fin NA) (vn : Fin NV), [kk, pm, s1, s2].Nodup → 10 ≤ vn.val →
    ∀ (A : ISt) (N Kmax : ℕ) (kf : ℕ → ℕ), A.v vn = N → A.v vONE = 1 →
      (∀ i < N, A.a kk i = kf i ∧ kf i < Kmax) → Room K (2 * N + Kmax + 4) →
      IRuns K (sort kk pm s1 s2 vn) A (1000 * (N + 1) * (Nat.size N + 1))
        (fun B => Fr (scratchV 10) [pm, s1, s2] A B ∧
          ∃ σ : ℕ → ℕ, (∀ j < N, B.a pm j = σ j ∧ σ j < N) ∧
            ((List.range N).map σ).Nodup ∧
            ∀ j1 j2, j1 < j2 → j2 < N → kf (σ j1) ≤ kf (σ j2))

def GreedySpec (greedy : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA →
    Fin NV → Fin NV → Fin NV → HS) : Prop :=
  ∀ (K : ℕ) (gs gm out s1 s2 s3 s4 : Fin NA) (vm vd vc : Fin NV),
    [gs, gm, out, s1, s2, s3, s4].Nodup → 20 ≤ vm.val → 20 ≤ vd.val → 20 ≤ vc.val →
    vm ≠ vc → vd ≠ vc → vm ≠ vd →
    ∀ (A : ISt) (n M d : ℕ) (start : ℕ → ℕ) (mem : ℕ → ℕ),
      A.v vN = n → A.v vm = M → A.v vd = d → 1 ≤ d → A.v vONE = 1 →
      (∀ g < M, A.a gs g = start g ∧ start g + d ≤ M * d) →
      (∀ k < M * d, A.a gm k = mem k ∧ mem k < n) →
      (∀ g < M, ∀ k1 < d, ∀ k2 < d, mem (start g + k1) = mem (start g + k2) → k1 = k2) →
      Room K (4 * (n + M * d) + 8) →
      IRuns K (greedy gs gm out s1 s2 s3 s4 vm vd vc) A (5000 * (n + M * d + 1))
        (fun B => Fr (scratchV 20 ++ [vc]) [out, s1, s2, s3, s4] A B ∧
          ∃ gl : List ℕ, B.v vc = gl.length ∧ (∀ k < gl.length, B.a out k = gl.getD k 0) ∧
            Greedy (Finset.range n)
              ((List.range M).map (fun g => ((List.range d).map (fun k => mem (start g + k))).toFinset))
              gl)

def TreeSpec (tree : Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA → Fin NA →
    Fin NV → HS) : Prop :=
  ∀ (K : ℕ) (pa bm mk s1 s2 s3 s4 s5 : Fin NA) (vt : Fin NV),
    [pa, bm, mk, s1, s2, s3, s4, s5].Nodup → 30 ≤ vt.val →
    ∀ (A : ISt) (n t : ℕ) (par bb : ℕ → ℕ) (dep : ℕ → ℕ), A.v vN = n → A.v vNP1 = n + 1 →
      A.v vt = t → A.v vONE = 1 →
      (∀ v < n, A.a pa v = par v ∧ par v ≤ n ∧ (par v < n → dep (par v) < dep v)) →
      (∀ v < n, A.a bm v = bb v) → Room K (4 * n + 8) → 4 * (∑ v ∈ Finset.range n, bb v) + 8 ≤ K →
      IRuns K (tree pa bm mk s1 s2 s3 s4 s5 vt) A (5000 * (n + 1))
        (fun B => Fr (scratchV 30) [mk, s1, s2, s3, s4, s5] A B ∧
          ∃ ret : ℕ → ℕ,
            let s : ℕ → ℕ := fun v =>
              (if v = n then 0 else bb v) + ∑ u ∈ (Finset.range n).filter (fun u => par u = v), ret u
            (∀ v ≤ n, ret v = if t < s v then 0 else s v) ∧
            ∀ v < n, B.a mk v = if t < s v then 1 else 0)

section FinalMath

variable (n m : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop)

def UnchSrc (p p' : ℕ → ℕ) (r x : ℕ) : Prop :=
  IsRep n p x ∧ p' x = x ∧ ¬ GenuineAt n m T H Cp thr p x ∧ SourceAt n m T H Cp thr p x ∧ p r ≠ x

def SortedTl (p : ℕ → ℕ) (x : ℕ) (xs : List ℕ) : Prop :=
  xs.Nodup ∧ (∀ u, u ∈ xs ↔ (u < n ∧ p u ≠ x ∧ 0 < wsum m T H Cp p u x)) ∧
    xs.Pairwise (fun u v => wsum m T H Cp p v x ≤ wsum m T H Cp p u x)

end FinalMath

def aPr : Fin NA := aX3

open Classical in

def FinalSpec (fin : HS) : Prop :=
  ∀ (K n m d LN LD r : ℕ) (T H Cp : ℕ → ℕ) (A : ISt) (p p' : ℕ → ℕ) (NR : ℕ),
    ArcsIn A n m d LN LD T H Cp → RoundRoom K n m d LN LD Cp → 1 ≤ d → 2 ≤ n →
    A.v vR = r → r < n →
    RepMap n p → RepMap n p' → MergeMap n m T H Cp (thrOf LN LD d) p p' →
    (∀ v < n, A.a aPO v = p v) → (∀ v < n, A.a aPart v = p' v) →
    A.v vNR = NR → NR ≤ m →
    RecordsOK n m T H Cp p NR (fun i => (A.a aRU i).toNat) (fun i => (A.a aRC i).toNat)
      (fun i => (A.a aRW i).toNat) → (∀ i < NR, 0 ≤ A.a aRU i ∧ 0 ≤ A.a aRC i ∧ 0 ≤ A.a aRW i) →
    (∀ x < n, p' x = x → (A.a aFlag x = 0 ∨ A.a aFlag x = 1) ∧
      (A.a aFlag x = 0 ↔ SourceAt n m T H Cp (thrOf LN LD d) p x)) →
    IRuns K fin A (10000 * (n + m + 1) * (Nat.size (n + m) + 1))
      (fun B => Fr (scratchV 40) (roundArrs.filter (fun t => t ≠ aPart ∧ t ≠ aPO)) A B ∧
        (∀ v < n, ¬ (p' v = v) → B.a aGP v = A.a aGP v) ∧
        ∃ (tl : ℕ → List ℕ) (gl : List ℕ),
          let thr := thrOf LN LD d
          let U : List ℕ := (List.range n).filter (fun x => UnchSrc n m T H Cp thr p p' r x)
          (∀ x ∈ U, SortedTl n m T H Cp p x (tl x)) ∧
          Greedy (Finset.range n) (U.flatMap (fun x => fullGroups d (tl x))) gl ∧
          (∀ q < n, p' q = q →
            (SourceAt n m T H Cp thr p q → B.a aGP q = n) ∧
            (¬ SourceAt n m T H Cp thr p q → ∃ u < n, B.a aGP q = u ∧ ∃ a c, IsRep n p a ∧
              IsRep n p c ∧ p u = a ∧ p' a ≠ q ∧ p' c = q ∧ thr (wsum m T H Cp p u c))) ∧
          ∀ v < n, B.a aPr v =
            if (v ∈ newSrc n m T H Cp thr p ∧ p' r ≠ v) ∨ (v ∈ gl ∧ v ≠ r) then 1 else 0)

open Classical in

structure TRunOK (G : IntegerInput) (r d : ℕ) (L : ℚ) (n m : ℕ) (T H Cp : ℕ → ℕ)
    (R : ℕ) (ps : ℕ → ℕ → ℕ) (gp : ℕ → ℤ) (tl : ℕ → List ℕ) (gl : List ℕ) : Prop where
  hn : G.n = n
  hm : G.arcs.length = m
  harcs : ∀ j < m, G.arcs[j]! = ⟨T j, H j, Cp j⟩
  hprep : Prepared G.network r
  hd : 1 ≤ d
  hdn : d ≤ n
  hL : 0 < L
  hR : 1 ≤ R
  ps0 : ∀ v < n, ps 0 v = v
  rep : ∀ i ≤ R, RepMap n (ps i)
  merge : ∀ i < R, MergeMap n m T H Cp (thrOf L.num.toNat L.den d) (ps i) (ps (i + 1))
  cont : ∀ i, 1 ≤ i → i < R → n / d < (newSrc n m T H Cp (thrOf L.num.toNat L.den d) (ps (i - 1))).card
  stop : (newSrc n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1))).card ≤ n / d
  joins : ∀ i < R, JoinParents n m T H Cp (thrOf L.num.toNat L.den d) (ps i) (ps (i + 1)) gp
  tails : ∀ x, UnchSrc n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1)) (ps R) r x →
    SortedTl n m T H Cp (ps (R - 1)) x (tl x)
  greedy : Greedy (Finset.range n)
    (((List.range n).filter (fun x => UnchSrc n m T H Cp (thrOf L.num.toNat L.den d)
      (ps (R - 1)) (ps R) r x)).flatMap (fun x => fullGroups d (tl x))) gl
  finals : ∀ q < n, ps R q = q →
    (SourceAt n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1)) q → gp q = n) ∧
    (¬ SourceAt n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1)) q → ∃ u < n, gp q = u ∧
      ∃ a c, IsRep n (ps (R - 1)) a ∧ IsRep n (ps (R - 1)) c ∧ ps (R - 1) u = a ∧ ps R a ≠ q ∧
        ps R c = q ∧ thrOf L.num.toNat L.den d (wsum m T H Cp (ps (R - 1)) u c))

def GuideAcyclic : Prop :=
  ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ) (n m : ℕ) (T H Cp : ℕ → ℕ) (R : ℕ) (ps : ℕ → ℕ → ℕ)
    (gp : ℕ → ℤ) (tl : ℕ → List ℕ) (gl : List ℕ),
    TRunOK G r d L n m T H Cp R ps gp tl gl →
    ∃ dep : ℕ → ℕ, ∀ v < n, 0 ≤ gp v ∧ (gp v).toNat ≤ n ∧
      ((gp v).toNat < n → dep (gp v).toNat < dep v)

open Classical in

def RunLegal : Prop :=
  ∀ (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) (n m : ℕ) (T H Cp : ℕ → ℕ) (R : ℕ)
    (ps : ℕ → ℕ → ℕ) (gp : ℕ → ℤ) (tl : ℕ → List ℕ) (gl : List ℕ) (ret : ℕ → ℕ),
    TRunOK G r d L n m T H Cp R ps gp tl gl → 1 ≤ t →
    (let par : ℕ → ℕ := fun v => (gp v).toNat
     let s : ℕ → ℕ := fun v =>
       (if v = n then 0 else b v) + ∑ u ∈ (Finset.range n).filter (fun u => par u = v), ret u
     ∀ v ≤ n, ret v = if t < s v then 0 else s v) →
    ∃ c, LegalConstruction G.network r d L b t c ∧
      c.terminals G.network r ((L : ℝ) / (4 * d)) b t =
        (Finset.range n).filter (fun v =>
          let par : ℕ → ℕ := fun v => (gp v).toNat
          let s : ℕ → ℕ := fun v =>
            (if v = n then 0 else b v) + ∑ u ∈ (Finset.range n).filter (fun u => par u = v), ret u
          (v ∈ newSrc n m T H Cp (thrOf L.num.toNat L.den d) (ps (R - 1)) ∧ ps R r ≠ v) ∨
            (v ∈ gl ∧ v ≠ r) ∨ (t < s v ∧ v ≠ r))

def RoundsLe : Prop :=
  ∀ (n m d : ℕ) (T H Cp : ℕ → ℕ) (thr : ℕ → Prop) (R : ℕ) (ps : ℕ → ℕ → ℕ),
    1 ≤ d → 1 ≤ n → (∀ v < n, ps 0 v = v) →
    (∀ i < R, ((Finset.range n).filter (fun x => ps (i + 1) x = x)).card +
      (newSrc n m T H Cp thr (ps i)).card ≤ ((Finset.range n).filter (fun x => ps i x = x)).card) →
    (∀ i, 1 ≤ i → i < R → n / d < (newSrc n m T H Cp thr (ps (i - 1))).card) →
    R ≤ d

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def wp (K : ℕ) : HS → (ISt → Prop) → ISt → Prop
  | .skip, Q, A => Q A
  | .setc x c, Q, A => |c| ≤ (K : ℤ) ∧ Q (A.setv x c)
  | .mov x y, Q, A => Q (A.setv x (A.v y))
  | .add x y z, Q, A => |A.v y + A.v z| ≤ (K : ℤ) ∧ Q (A.setv x (A.v y + A.v z))
  | .sub x y z, Q, A => |A.v y - A.v z| ≤ (K : ℤ) ∧ Q (A.setv x (A.v y - A.v z))
  | .mul x y z, Q, A => |A.v y * A.v z| ≤ (K : ℤ) ∧ Q (A.setv x (A.v y * A.v z))
  | .aget x t i, Q, A => IWin K (A.v i) ∧ Q (A.setv x (A.a t (A.v i).toNat))
  | .aset t i y, Q, A => IWin K (A.v i) ∧ Q (A.seta t (A.v i).toNat (A.v y))
  | .eget x p, Q, A => 0 ≤ A.v p ∧ Q (A.setv x (A.e (A.v p).toNat))
  | .eset p y, Q, A => 0 ≤ A.v p ∧ Q (A.sete (A.v p).toNat (A.v y))
  | .seq a b, Q, A => wp K a (wp K b Q) A
  | .ite c a b, Q, A => (A.v c < 0 → wp K a Q A) ∧ (¬ A.v c < 0 → wp K b Q A)
  | .loop _ _, _, _ => False
  | .flow _ _, _, _ => False

def wcost : HS → ℕ
  | .skip => 0
  | .setc _ c => cC c
  | .mov _ _ => 2
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .aget _ t _ => cA t
  | .aset t _ _ => cA t
  | .eget _ _ => 1
  | .eset _ _ => 1
  | .seq a b => wcost a + wcost b
  | .ite _ a b => max (wcost a) (wcost b) + 5
  | .loop _ _ => 0
  | .flow _ _ => 0

theorem wp_ok {K : ℕ} : ∀ (s : HS) (Q : ISt → Prop) (A : ISt), wp K s Q A → IRuns K s A (wcost s) Q
  | .skip, Q, A, h => ⟨0, A, IExec.skip A, h, le_refl _⟩
  | .setc x c, Q, A, h => ⟨_, _, IExec.setc x c A h.1, h.2, le_refl _⟩
  | .mov x y, Q, A, h => ⟨_, _, IExec.mov x y A, h, le_refl _⟩
  | .add x y z, Q, A, h => ⟨_, _, IExec.add x y z A h.1, h.2, le_refl _⟩
  | .sub x y z, Q, A, h => ⟨_, _, IExec.sub x y z A h.1, h.2, le_refl _⟩
  | .mul x y z, Q, A, h => ⟨_, _, IExec.mul x y z A h.1, h.2, le_refl _⟩
  | .aget x t i, Q, A, h => ⟨_, _, IExec.aget x t i A h.1, h.2, le_refl _⟩
  | .aset t i y, Q, A, h => ⟨_, _, IExec.aset t i y A h.1, h.2, le_refl _⟩
  | .eget x p, Q, A, h => ⟨_, _, IExec.eget x p A h.1, h.2, le_refl _⟩
  | .eset p y, Q, A, h => ⟨_, _, IExec.eset p y A h.1, h.2, le_refl _⟩
  | .seq a b, Q, A, h => IRuns.seq (wp_ok a _ A h) (fun A1 h1 => wp_ok b Q A1 h1)
  | .ite c a b, Q, A, h => IRuns.ite (fun hc => wp_ok a Q A (h.1 hc)) (fun hc => wp_ok b Q A (h.2 hc))
  | .loop _ _, _, _, h => h.elim
  | .flow _ _, _, _, h => h.elim

theorem wp_mono {K : ℕ} : ∀ (s : HS) (Q Q' : ISt → Prop) (A : ISt), (∀ B, Q B → Q' B) →
    wp K s Q A → wp K s Q' A
  | .skip, _, _, _, hQ, h => hQ _ h
  | .setc _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .mov _ _, _, _, _, hQ, h => hQ _ h
  | .add _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .sub _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .mul _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .aget _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .aset _ _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .eget _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .eset _ _, _, _, _, hQ, h => ⟨h.1, hQ _ h.2⟩
  | .seq a b, Q, Q', A, hQ, h => wp_mono a _ _ A (fun B hB => wp_mono b Q Q' B hQ hB) h
  | .ite _ a b, Q, Q', A, hQ, h => ⟨fun hc => wp_mono a Q Q' A hQ (h.1 hc),
      fun hc => wp_mono b Q Q' A hQ (h.2 hc)⟩
  | .loop _ _, _, _, _, _, h => h.elim
  | .flow _ _, _, _, _, _, h => h.elim

theorem wp_seq_runs {K : ℕ} (a b : HS) (A : ISt) (c : ℕ) (Q : ISt → Prop)
    (h : wp K a (fun B => IRuns K b B c Q) A) : IRuns K (.seq a b) A (wcost a + c) Q :=
  IRuns.seq (wp_ok a _ A h) (fun _ h1 => h1)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def plainOf (P : WordProgram) : List Instr :=
  P.map fun | .scalar i => i | .flow _ _ => .reject

theorem plainOf_getD (P : WordProgram) (pc : ℕ) (i : Instr) (h : P[pc]? = some (.scalar i)) :
    (plainOf P).getD pc .reject = i := by
  unfold plainOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl

theorem exec_of_wordRun {W : ℕ} {P : WordProgram} {O : IntegerQuery → IntegerAnswer}
    {pc : ℕ} {m : ℤ → BitVec W} {t : ℕ} {tr : List IntegerQuery} {out : ℤ → BitVec W}
    (h : WordRun P O pc m t tr out) : tr = [] → exec (plainOf P) t pc m = some (true, out) := by
  induction h with
  | halt pc m hh =>
    intro _
    show exec (plainOf P) (0 + 1) pc m = some (true, m)
    simp only [exec, plainOf_getD P pc _ hh]
  | scalar pc pc' m m' out time trace i hh step rest ih =>
    intro htr
    have e := ih htr
    have hg := plainOf_getD P pc i hh
    show exec (plainOf P) (time + 1) pc m = some (true, out)
    cases i with
    | one a => simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
               obtain ⟨rfl, rfl⟩ := step; simp only [exec, hg]; exact e
    | add a b c => simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
                   obtain ⟨rfl, rfl⟩ := step; simp only [exec, hg]; exact e
    | sub a b c => simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
                   obtain ⟨rfl, rfl⟩ := step; simp only [exec, hg]; exact e
    | mul a b c => simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
                   obtain ⟨rfl, rfl⟩ := step; simp only [exec, hg]; exact e
    | load a b => simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
                  obtain ⟨rfl, rfl⟩ := step; simp only [exec, hg]; exact e
    | store a b => simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
                   obtain ⟨rfl, rfl⟩ := step; simp only [exec, hg]; exact e
    | bltz a l => simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at step
                  obtain ⟨rfl, rfl⟩ := step; simp only [exec, hg]; exact e
    | accept => simp [scalarNext] at step
    | reject => simp [scalarNext] at step
  | flow pc m out time trace request response hh valid rest ih =>
    intro htr; simp at htr

def I0 (words : List ℤ) : ISt := ⟨fun _ => 0, fun _ _ => 0, fun n => words.getD n 0⟩

def dummyO : IntegerQuery → IntegerAnswer := fun _ => ⟨[], ∅⟩

theorem rep_loadWords (W : ℕ) (words : List ℤ) :
    Rep (loadWords W words) (⟨fun _ => BitVec.ofInt W 0, fun _ _ => BitVec.ofInt W 0,
      fun n => BitVec.ofInt W (words.getD n 0)⟩ : St W) := by
  refine ⟨fun x => ?_, fun t k => ?_, fun n => ?_⟩
  · simp only [loadWords]; rw [if_pos (by unfold vaddr; omega)]; simp
  · simp only [loadWords]; rw [if_pos (by unfold aaddr; omega)]; simp
  · simp only [loadWords]; rw [if_neg (by omega)]; simp

theorem irel_I0 (W : ℕ) (words : List ℤ) :
    IRel (⟨fun _ => BitVec.ofInt W 0, fun _ _ => BitVec.ofInt W 0,
      fun n => BitVec.ofInt W (words.getD n 0)⟩ : St W) (I0 words) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem plain_run_of_iexec {W K : ℕ} (hK : K < 2 ^ (W - 1)) (hW : 1 ≤ W) (s : HS) (words : List ℤ)
    (hb : ∀ n, |words.getD n 0| ≤ (K : ℤ)) {t : ℕ} {I' : ISt} (h : IExec K s (I0 words) t I') :
    ∃ m' : ℤ → BitVec W, exec (plainOf (Stmt.prog hcfg s.compile)) (t + 1) 0 (loadWords W words) =
      some (true, m') ∧ ∀ n : ℕ, m' n = BitVec.ofInt W (I'.e n) := by
  have hbnd : (I0 words).Bnd K := by
    refine ⟨fun _ => by simp [I0], fun _ _ => by simp [I0], fun n => hb n⟩
  obtain ⟨B', E, r'⟩ := IExec.sim (O := dummyO) hK hW h hbnd _ (irel_I0 W words)
  obtain ⟨m', E', R'⟩ := HExec.sim E _ (rep_loadWords W words)
  have WR := Stmt.prog_run hcfg (by omega) E'
  refine ⟨m', exec_of_wordRun WR rfl, fun n => ?_⟩
  rw [R'.2.2 n, r'.2.2 n]

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def mainQ (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) : ℕ :=
  G.n + G.arcs.length + r + d + t + L.num.natAbs + L.den +
    (G.arcs.map (fun e => e.capacity)).sum + (∑ v ∈ Finset.range G.n, b v) + 1

def MainRoom (K : ℕ) (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ) : Prop :=
  1000 * mainQ G r d L b t ^ 3 ≤ K

def MainCost (G : IntegerInput) (d : ℕ) : ℕ :=
  1000000 * d * (G.n + G.arcs.length + 1) * (Nat.size (G.n + G.arcs.length) + 1)

def MainOK (prog : HS) : Prop :=
  ∀ (K : ℕ) (G : IntegerInput) (r d : ℕ) (L : ℚ) (b : ℕ → ℕ) (t : ℕ),
    TerminalParameters G r d L b t → MainRoom K G r d L b t →
    IRuns K prog (I0 (terminalWords G r d L b t)) (MainCost G d)
      (fun B => ∃ c, LegalConstruction G.network r d L b t c ∧
        ∀ v < G.n, B.e ((terminalWords G r d L b t).length + v) =
          if v ∈ c.terminals G.network r ((L : ℝ) / (4 * d)) b t then 1 else 0)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def csrProg (key st ord tmp : Fin NA) (vn vk : Fin NV) : HS :=
  seqs [ hfor 0 1 vk vONE (seqs [.setc 2 0, .aset tmp 0 2]),
         hfor 0 1 vn vONE (seqs [.aget 2 key 0, .aget 3 tmp 2, .add 3 3 vONE, .aset tmp 2 3]),
         .setc 2 0, .setc 3 0, .aset st 3 2,
         hfor 0 1 vk vONE (seqs [.aget 3 tmp 0, .aset tmp 0 2, .add 2 2 3, .add 4 0 vONE, .aset st 4 2]),
         hfor 0 1 vn vONE (seqs [.aget 2 key 0, .aget 3 tmp 2, .aset ord 3 0, .add 3 3 vONE,
           .aset tmp 2 3]) ]

def csr_cnt (kf : ℕ → ℕ) (k c : ℕ) : ℕ := ((List.range k).filter (fun i => kf i = c)).length
def csr_pre (kf : ℕ → ℕ) (N c : ℕ) : ℕ := ((List.range N).filter (fun i => kf i < c)).length

theorem csr_cnt_succ (kf : ℕ → ℕ) (k c : ℕ) :
    csr_cnt kf (k + 1) c = csr_cnt kf k c + if kf k = c then 1 else 0 := by
  unfold csr_cnt; rw [List.range_succ, List.filter_append]
  by_cases h : kf k = c <;> simp [h]

theorem csr_cnt_mono (kf : ℕ → ℕ) (c : ℕ) {k k' : ℕ} (h : k ≤ k') : csr_cnt kf k c ≤ csr_cnt kf k' c := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [csr_cnt_succ]; omega

theorem csr_pre_succ (kf : ℕ → ℕ) (N c : ℕ) : csr_pre kf N (c + 1) = csr_pre kf N c + csr_cnt kf N c := by
  induction N with
  | zero => simp [csr_pre, csr_cnt]
  | succ N ih =>
    have e1 : csr_pre kf (N + 1) (c + 1) = csr_pre kf N (c + 1) + if kf N < c + 1 then 1 else 0 := by
      unfold csr_pre; rw [List.range_succ, List.filter_append]
      by_cases h : kf N < c + 1
      · have h' : kf N ≤ c := by omega
        simp [List.filter_cons, h, h']
      · have h' : ¬ kf N ≤ c := by omega
        simp [List.filter_cons, h, h']
    have e2 : csr_pre kf (N + 1) c = csr_pre kf N c + if kf N < c then 1 else 0 := by
      unfold csr_pre; rw [List.range_succ, List.filter_append]
      by_cases h : kf N < c <;> simp [h]
    rw [e1, e2, csr_cnt_succ, ih]
    split_ifs <;> omega

theorem csr_pre_zero (kf : ℕ → ℕ) (N : ℕ) : csr_pre kf N 0 = 0 := by simp [csr_pre]

theorem csr_pre_mono (kf : ℕ → ℕ) (N : ℕ) {c c' : ℕ} (h : c ≤ c') : csr_pre kf N c ≤ csr_pre kf N c' := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [csr_pre_succ]; omega

theorem csr_pre_le (kf : ℕ → ℕ) (N c : ℕ) : csr_pre kf N c ≤ N := by
  unfold csr_pre
  exact (List.length_filter_le _ _).trans (by simp)

theorem csr_iwin (K i : ℕ) (h : 100 + 32 * i + 32 ≤ K) : IWin K (i : ℤ) :=
  ⟨by positivity, by exact_mod_cast h⟩

theorem csr_abs (K a : ℕ) (h : a ≤ K) : |(a : ℤ)| ≤ (K : ℤ) := by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast h

theorem csr_one_ne (x : Fin NV) (hx : x.val < 8) : vONE ≠ x := by
  intro h; subst h; exact absurd hx (by decide)

theorem csr_ph2_step (K : ℕ) (key tmp : Fin NA) (B : ISt) (k c0 v : ℕ)
    (hk : B.v 0 = k) (hone : B.v vONE = 1) (hkey : B.a key k = c0) (htmp : B.a tmp c0 = v)
    (hw1 : 100 + 32 * k + 32 ≤ K) (hw2 : 100 + 32 * c0 + 32 ≤ K) (hv : v + 1 ≤ K) :
    IRuns K (seqs [.aget 2 key 0, .aget 3 tmp 2, .add 3 3 vONE, .aset tmp 2 3]) B (30 + (30 + (1 + (30 + 0))))
      (fun B' => B'.a = (B.seta tmp c0 ((v : ℤ) + 1)).a ∧ B'.e = B.e ∧
        ∀ x : Fin NV, x ≠ 2 → x ≠ 3 → B'.v x = B.v x) := by
  have o2 := csr_one_ne 2 (by decide)
  have o3 := csr_one_ne 3 (by decide)
  refine IRuns.seqs_cons (IRuns.aget 2 key 0 B (by rw [hk]; exact csr_iwin K k hw1)) (fun B1 e1 => ?_)
  subst e1
  refine IRuns.seqs_cons (IRuns.aget 3 tmp 2 _ (by simp [hk, hkey]; exact csr_iwin K c0 hw2))
    (fun B2 e2 => ?_)
  subst e2
  refine IRuns.seqs_cons (IRuns.add 3 3 vONE _ (by simp [hk, hkey, htmp, o2, o3, hone]; exact csr_abs K (v + 1) hv |>.trans_eq' (by push_cast; ring)))
    (fun B3 e3 => ?_)
  subst e3
  refine IRuns.seqs_cons (IRuns.aset tmp 2 3 _ (by simp [hk, hkey]; exact csr_iwin K c0 hw2))
    (fun B4 e4 => ?_)
  subst e4
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B5 e5 => ?_)
  subst e5
  refine ⟨?_, rfl, fun x h2 h3 => by simp [h2, h3]⟩
  simp [ISt.seta, hk, hkey, htmp, o2, o3, hone]

theorem csr_ph1_step (K : ℕ) (tmp : Fin NA) (B : ISt) (k : ℕ)
    (hk : B.v 0 = k) (hw : 100 + 32 * k + 32 ≤ K) :
    IRuns K (seqs [.setc 2 0, .aset tmp 0 2]) B (cC 0 + (30 + 0))
      (fun B' => B'.a = (B.seta tmp k 0).a ∧ B'.e = B.e ∧ ∀ x : Fin NV, x ≠ 2 → B'.v x = B.v x) := by
  refine IRuns.seqs_cons (IRuns.setc 2 0 B (by simp)) (fun B1 e1 => ?_)
  subst e1
  refine IRuns.seqs_cons (IRuns.aset tmp 0 2 _ (by simp [hk]; exact csr_iwin K k hw)) (fun B2 e2 => ?_)
  subst e2
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B3 e3 => ?_)
  subst e3
  refine ⟨?_, rfl, fun x h2 => by simp [h2]⟩
  simp [ISt.seta, hk]

theorem csr_ph3_step (K : ℕ) (st tmp : Fin NA) (B : ISt) (k s y : ℕ)
    (hk : B.v 0 = k) (hone : B.v vONE = 1) (hs : B.v 2 = s) (htmp : B.a tmp k = y)
    (hw : 100 + 32 * (k + 1) + 32 ≤ K) (hsy : s + y ≤ K) :
    IRuns K (seqs [.aget 3 tmp 0, .aset tmp 0 2, .add 2 2 3, .add 4 0 vONE, .aset st 4 2]) B
      (30 + (30 + (1 + (1 + (30 + 0)))))
      (fun B' => B'.a = ((B.seta tmp k s).seta st (k + 1) ((s : ℤ) + y)).a ∧ B'.e = B.e ∧
        B'.v 2 = (s : ℤ) + y ∧ ∀ x : Fin NV, x ≠ 2 → x ≠ 3 → x ≠ 4 → B'.v x = B.v x) := by
  have o2 := csr_one_ne 2 (by decide)
  have o3 := csr_one_ne 3 (by decide)
  have o4 := csr_one_ne 4 (by decide)
  have hw0 : 100 + 32 * k + 32 ≤ K := by omega
  refine IRuns.seqs_cons (IRuns.aget 3 tmp 0 B (by rw [hk]; exact csr_iwin K k hw0)) (fun B1 e1 => ?_)
  subst e1
  refine IRuns.seqs_cons (IRuns.aset tmp 0 2 _ (by simp [hk]; exact csr_iwin K k hw0)) (fun B2 e2 => ?_)
  subst e2
  refine IRuns.seqs_cons (IRuns.add 2 2 3 _ (by
    simp [hk, hs, htmp]; exact csr_abs K (s + y) hsy |>.trans_eq' (by push_cast; ring)))
    (fun B3 e3 => ?_)
  subst e3
  refine IRuns.seqs_cons (IRuns.add 4 0 vONE _ (by
    simp [hk, o2, o3, o4, hone]; exact csr_abs K (k + 1) (by omega) |>.trans_eq' (by push_cast; ring)))
    (fun B4 e4 => ?_)
  subst e4
  refine IRuns.seqs_cons (IRuns.aset st 4 2 _ (by
    simp [hk, o2, o3, o4, hone]
    have := csr_iwin K (k + 1) hw; push_cast at this; exact this)) (fun B5 e5 => ?_)
  subst e5
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B6 e6 => ?_)
  subst e6
  refine ⟨?_, rfl, by simp [hk, hs, htmp], fun x h2 h3 h4 => by simp [h2, h3, h4]⟩
  simp [ISt.seta, hk, hs, htmp, o2, o3, o4, hone]

theorem csr_ph4_step (K : ℕ) (key ord tmp : Fin NA) (B : ISt) (k c0 y : ℕ)
    (hk : B.v 0 = k) (hone : B.v vONE = 1) (hkey : B.a key k = c0) (htmp : B.a tmp c0 = y)
    (hw1 : 100 + 32 * k + 32 ≤ K) (hw2 : 100 + 32 * c0 + 32 ≤ K) (hw3 : 100 + 32 * y + 32 ≤ K)
    (hv : y + 1 ≤ K) :
    IRuns K (seqs [.aget 2 key 0, .aget 3 tmp 2, .aset ord 3 0, .add 3 3 vONE, .aset tmp 2 3]) B
      (30 + (30 + (30 + (1 + (30 + 0)))))
      (fun B' => B'.a = ((B.seta ord y k).seta tmp c0 ((y : ℤ) + 1)).a ∧ B'.e = B.e ∧
        ∀ x : Fin NV, x ≠ 2 → x ≠ 3 → B'.v x = B.v x) := by
  have o2 := csr_one_ne 2 (by decide)
  have o3 := csr_one_ne 3 (by decide)
  refine IRuns.seqs_cons (IRuns.aget 2 key 0 B (by rw [hk]; exact csr_iwin K k hw1)) (fun B1 e1 => ?_)
  subst e1
  refine IRuns.seqs_cons (IRuns.aget 3 tmp 2 _ (by simp [hk, hkey]; exact csr_iwin K c0 hw2))
    (fun B2 e2 => ?_)
  subst e2
  refine IRuns.seqs_cons (IRuns.aset ord 3 0 _ (by simp [hk, hkey, htmp]; exact csr_iwin K y hw3))
    (fun B3 e3 => ?_)
  subst e3
  refine IRuns.seqs_cons (IRuns.add 3 3 vONE _ (by
    simp [hk, hkey, htmp, o2, o3, hone]; exact csr_abs K (y + 1) hv |>.trans_eq' (by push_cast; ring)))
    (fun B4 e4 => ?_)
  subst e4
  refine IRuns.seqs_cons (IRuns.aset tmp 2 3 _ (by simp [hk, hkey]; exact csr_iwin K c0 hw2))
    (fun B5 e5 => ?_)
  subst e5
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B6 e6 => ?_)
  subst e6
  refine ⟨?_, rfl, fun x h2 h3 => by simp [h2, h3]⟩
  simp [ISt.seta, hk, hkey, htmp, o2, o3, hone]

def csr_fr (st ord tmp : Fin NA) (A B : ISt) : Prop :=
  (∀ x : Fin NV, 8 ≤ x.val → B.v x = A.v x) ∧ (∀ t, t ≠ st → t ≠ ord → t ≠ tmp → B.a t = A.a t) ∧
    B.e = A.e

theorem csr_fr_refl (st ord tmp : Fin NA) (A : ISt) : csr_fr st ord tmp A A :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, rfl⟩

theorem csr_fr_trans {st ord tmp : Fin NA} {A B C : ISt} (h1 : csr_fr st ord tmp A B)
    (h2 : csr_fr st ord tmp B C) : csr_fr st ord tmp A C :=
  ⟨fun x hx => (h2.1 x hx).trans (h1.1 x hx), fun t a b c => (h2.2.1 t a b c).trans (h1.2.1 t a b c),
    h2.2.2.trans h1.2.2⟩

theorem csr_ne_small (x : Fin NV) (hx : 8 ≤ x.val) (y : Fin NV) (hy : y.val < 8) : x ≠ y := by
  intro h; subst h; omega

theorem csr_fr_setv {st ord tmp : Fin NA} {A B : ISt} (h : csr_fr st ord tmp A B) (x : Fin NV)
    (hx : x.val < 8) (w : ℤ) : csr_fr st ord tmp A (B.setv x w) :=
  ⟨fun y hy => by simp [csr_ne_small y hy x hx]; exact h.1 y hy, fun t a b c => h.2.1 t a b c, h.2.2⟩

theorem csr_seta_other (B : ISt) (u t : Fin NA) (i : ℕ) (w : ℤ) (h : t ≠ u) :
    (B.seta u i w).a t = B.a t := by
  funext l; simp [h]

theorem csr_fr_Fr {st ord tmp : Fin NA} {A B : ISt} (h : csr_fr st ord tmp A B) :
    Fr (scratchV 8) [st, ord, tmp] A B := by
  refine ⟨fun x hx => h.1 x ?_, fun t ht => ?_, h.2.2⟩
  · simp only [scratchV, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    exact h.2.1 t ht.1 ht.2.1 ht.2.2

theorem csr_ph1 (K : ℕ) (st ord tmp : Fin NA) (vk : Fin NV) (hvk : 8 ≤ vk.val) (A : ISt) (Kk : ℕ)
    (hKk : A.v vk = Kk) (hone : A.v vONE = 1) (hroom : 100 + 32 * Kk + 64 ≤ K) (hot : ord ≠ tmp)
    (hst : st ≠ tmp) :
    IRuns K (hfor 0 1 vk vONE (seqs [.setc 2 0, .aset tmp 0 2])) A (Kk * (cC 0 + (30 + 0) + 7) + 10)
      (fun B => csr_fr st ord tmp A B ∧ ∀ c < Kk, B.a tmp c = 0) := by
  refine ifor_runs_le 0 1 vk vONE (by decide) (csr_ne_small vk hvk 0 (by decide))
    (csr_ne_small vk hvk 1 (by decide)) _ Kk _ (fun k B => csr_fr st ord tmp A B ∧ ∀ c < k, B.a tmp c = 0)
    A hKk hone (csr_one_ne 0 (by decide)) (csr_one_ne 1 (by decide)) (by omega) ?_ ?_ ?_
  · intro k B w h
    exact ⟨⟨csr_fr_setv h.1 0 (by decide) w, h.2⟩, ⟨csr_fr_setv h.1 1 (by decide) w, h.2⟩⟩
  · exact ⟨csr_fr_refl _ _ _ _, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  · intro k hk B hI hi hc ho
    refine (csr_ph1_step K tmp B k hi (by omega)).mono (le_refl _) (fun B' hB' => ?_)
    obtain ⟨ha, he, hv⟩ := hB'
    refine ⟨⟨csr_fr_trans hI.1 ⟨fun x hx => hv x (csr_ne_small x hx 2 (by decide)),
      fun t _ _ h3 => by rw [ha]; exact csr_seta_other B tmp t k 0 h3, he⟩, fun c hc' => ?_⟩,
      by rw [hv 0 (by decide)]; exact hi, by rw [hv 1 (by decide)]; exact hc,
      by rw [hv vONE (csr_one_ne 2 (by decide))]; exact ho⟩
    rw [ha]; simp only [ISt.seta_a, true_and]
    by_cases hck : c = k
    · simp [hck]
    · rw [if_neg hck]; exact hI.2 c (by omega)

theorem csr_ph2 (K : ℕ) (key st ord tmp : Fin NA) (vn : Fin NV) (hvn : 8 ≤ vn.val) (A : ISt)
    (N Kk : ℕ) (kf : ℕ → ℕ) (hN : A.v vn = N) (hone : A.v vONE = 1)
    (hkey : ∀ i < N, A.a key i = kf i ∧ kf i < Kk) (hroom : 100 + 32 * (N + Kk + 2) + 64 ≤ K)
    (hks : key ≠ st) (hko : key ≠ ord) (hkt : key ≠ tmp) (hz : ∀ c < Kk, A.a tmp c = 0) :
    IRuns K (hfor 0 1 vn vONE (seqs [.aget 2 key 0, .aget 3 tmp 2, .add 3 3 vONE, .aset tmp 2 3])) A
      (N * (30 + (30 + (1 + (30 + 0))) + 7) + 10)
      (fun B => csr_fr st ord tmp A B ∧ ∀ c < Kk, B.a tmp c = csr_cnt kf N c) := by
  refine ifor_runs_le 0 1 vn vONE (by decide) (csr_ne_small vn hvn 0 (by decide))
    (csr_ne_small vn hvn 1 (by decide)) _ N _
    (fun k B => csr_fr st ord tmp A B ∧ ∀ c < Kk, B.a tmp c = csr_cnt kf k c)
    A hN hone (csr_one_ne 0 (by decide)) (csr_one_ne 1 (by decide)) (by omega) ?_ ?_ ?_
  · intro k B w h
    exact ⟨⟨csr_fr_setv h.1 0 (by decide) w, h.2⟩, ⟨csr_fr_setv h.1 1 (by decide) w, h.2⟩⟩
  · exact ⟨csr_fr_refl _ _ _ _, fun c hc => by rw [hz c hc]; simp [csr_cnt]⟩
  · intro k hk B hI hi hc ho
    obtain ⟨hk1, hk2⟩ := hkey k hk
    have hbk : B.a key k = kf k := by rw [hI.1.2.1 key hks hko hkt]; exact hk1
    have hcl : csr_cnt kf k (kf k) ≤ k := by
      unfold csr_cnt; exact (List.length_filter_le _ _).trans (by simp)
    refine (csr_ph2_step K key tmp B k (kf k) (csr_cnt kf k (kf k)) hi ho hbk (hI.2 _ hk2)
      (by omega) (by omega) (by omega)).mono (le_refl _) (fun B' hB' => ?_)
    obtain ⟨ha, he, hv⟩ := hB'
    refine ⟨⟨csr_fr_trans hI.1 ⟨fun x hx => hv x (csr_ne_small x hx 2 (by decide))
        (csr_ne_small x hx 3 (by decide)),
      fun t _ _ h3 => by rw [ha]; exact csr_seta_other B tmp t _ _ h3, he⟩, fun c hc' => ?_⟩,
      by rw [hv 0 (by decide) (by decide)]; exact hi, by rw [hv 1 (by decide) (by decide)]; exact hc,
      by rw [hv vONE (csr_one_ne 2 (by decide)) (csr_one_ne 3 (by decide))]; exact ho⟩
    rw [ha]; simp only [ISt.seta_a, true_and]
    rw [csr_cnt_succ]
    by_cases hck : c = kf k
    · subst hck; simp
    · rw [if_neg hck, hI.2 c hc', if_neg (Ne.symm hck)]; simp

theorem csr_ph3 (K : ℕ) (st ord tmp : Fin NA) (vk : Fin NV) (hvk : 8 ≤ vk.val) (A : ISt)
    (N Kk : ℕ) (kf : ℕ → ℕ) (hKk : A.v vk = Kk) (hone : A.v vONE = 1)
    (hroom : 100 + 32 * (N + Kk + 2) + 64 ≤ K) (hst : st ≠ tmp) (hso : st ≠ ord) (hot : ord ≠ tmp)
    (h2 : A.v 2 = 0) (hst0 : A.a st 0 = 0) (htmp : ∀ c < Kk, A.a tmp c = csr_cnt kf N c) :
    IRuns K (hfor 0 1 vk vONE
        (seqs [.aget 3 tmp 0, .aset tmp 0 2, .add 2 2 3, .add 4 0 vONE, .aset st 4 2])) A
      (Kk * (30 + (30 + (1 + (1 + (30 + 0)))) + 7) + 10)
      (fun B => csr_fr st ord tmp A B ∧ (∀ c ≤ Kk, B.a st c = csr_pre kf N c) ∧
        ∀ c < Kk, B.a tmp c = csr_pre kf N c) := by
  refine (ifor_runs_le 0 1 vk vONE (by decide) (csr_ne_small vk hvk 0 (by decide))
    (csr_ne_small vk hvk 1 (by decide)) _ Kk _
    (fun k B => csr_fr st ord tmp A B ∧ B.v 2 = csr_pre kf N k ∧
      (∀ c ≤ k, B.a st c = csr_pre kf N c) ∧ (∀ c < k, B.a tmp c = csr_pre kf N c) ∧
      (∀ c, k ≤ c → c < Kk → B.a tmp c = csr_cnt kf N c))
    A hKk hone (csr_one_ne 0 (by decide)) (csr_one_ne 1 (by decide)) (by omega) ?_ ?_ ?_).mono
    (le_refl _) (fun B hB => ⟨hB.1, hB.2.2.1, hB.2.2.2.1⟩)
  · intro k B w h
    refine ⟨⟨csr_fr_setv h.1 0 (by decide) w, by simpa using h.2.1, h.2.2⟩,
      ⟨csr_fr_setv h.1 1 (by decide) w, by simpa using h.2.1, h.2.2⟩⟩
  · refine ⟨csr_fr_refl _ _ _ _, by rw [h2, csr_pre_zero]; simp, fun c hc => ?_,
      fun c hc => absurd hc (Nat.not_lt_zero _), fun c _ hc => htmp c hc⟩
    have : c = 0 := by omega
    subst this; rw [hst0, csr_pre_zero]; simp
  · intro k hk B hI hi hc ho
    obtain ⟨hfr, hs, hstc, htl, htr⟩ := hI
    have hpk := csr_pre_le kf N (k + 1)
    rw [csr_pre_succ] at hpk
    refine (csr_ph3_step K st tmp B k (csr_pre kf N k) (csr_cnt kf N k) hi ho hs (htr k le_rfl hk)
      (by omega) (by omega)).mono (le_refl _) (fun B' hB' => ?_)
    obtain ⟨ha, he, h2', hv⟩ := hB'
    refine ⟨⟨csr_fr_trans hfr ⟨fun x hx => hv x (csr_ne_small x hx 2 (by decide))
        (csr_ne_small x hx 3 (by decide)) (csr_ne_small x hx 4 (by decide)),
      fun t h1 _ h3 => by
        rw [ha, csr_seta_other _ st t _ _ h1, csr_seta_other _ tmp t _ _ h3], he⟩,
      by rw [h2', csr_pre_succ]; push_cast; ring, fun c hc' => ?_, fun c hc' => ?_, fun c h1 h2 => ?_⟩,
      by rw [hv 0 (by decide) (by decide) (by decide)]; exact hi,
      by rw [hv 1 (by decide) (by decide) (by decide)]; exact hc,
      by rw [hv vONE (csr_one_ne 2 (by decide)) (csr_one_ne 3 (by decide)) (csr_one_ne 4 (by decide))]
         exact ho⟩
    · rw [ha]; simp only [ISt.seta_a, true_and]
      by_cases hck : c = k + 1
      · subst hck; simp [csr_pre_succ]
      · rw [if_neg hck, if_neg (fun h => hst h.1)]; exact hstc c (by omega)
    · rw [ha]; simp only [ISt.seta_a, true_and]
      rw [if_neg (fun h => hst.symm h.1)]
      by_cases hck : c = k
      · subst hck; simp
      · rw [if_neg hck]; exact htl c (by omega)
    · rw [ha]; simp only [ISt.seta_a, true_and]
      rw [if_neg (fun h => hst.symm h.1), if_neg (by omega)]
      exact htr c (by omega) h2

theorem csr_disj (kf : ℕ → ℕ) (N k c c0 j : ℕ) (hc : c ≠ c0) (hlt : csr_cnt kf k c0 < csr_cnt kf N c0)
    (hkN : k ≤ N) (hj1 : csr_pre kf N c ≤ j) (hj2 : j < csr_pre kf N c + csr_cnt kf k c) :
    j ≠ csr_pre kf N c0 + csr_cnt kf k c0 := by
  have hm := csr_cnt_mono kf c hkN
  rcases Nat.lt_or_gt_of_ne hc with h | h
  · have e1 := csr_pre_succ kf N c
    have e2 := csr_pre_mono kf N (show c + 1 ≤ c0 by omega)
    omega
  · have e1 := csr_pre_succ kf N c0
    have e2 := csr_pre_mono kf N (show c0 + 1 ≤ c by omega)
    omega

theorem csr_ph4 (K : ℕ) (key st ord tmp : Fin NA) (vn : Fin NV) (hvn : 8 ≤ vn.val) (A : ISt)
    (N Kk : ℕ) (kf : ℕ → ℕ) (hN : A.v vn = N) (hone : A.v vONE = 1)
    (hkey : ∀ i < N, A.a key i = kf i ∧ kf i < Kk) (hroom : 100 + 32 * (N + Kk + 2) + 64 ≤ K)
    (hks : key ≠ st) (hko : key ≠ ord) (hkt : key ≠ tmp) (hst : st ≠ tmp) (hso : st ≠ ord)
    (hot : ord ≠ tmp)
    (hstc : ∀ c ≤ Kk, A.a st c = csr_pre kf N c) (htmp : ∀ c < Kk, A.a tmp c = csr_pre kf N c) :
    IRuns K (hfor 0 1 vn vONE (seqs [.aget 2 key 0, .aget 3 tmp 2, .aset ord 3 0, .add 3 3 vONE,
        .aset tmp 2 3])) A
      (N * (30 + (30 + (30 + (1 + (30 + 0)))) + 7) + 10)
      (fun B => csr_fr st ord tmp A B ∧ (∀ c ≤ Kk, B.a st c = csr_pre kf N c) ∧
        ∀ c < Kk, (List.range' (csr_pre kf N c) (csr_cnt kf N c)).map (fun j => (B.a ord j).toNat) =
          (List.range N).filter (fun i => kf i = c)) := by
  refine (ifor_runs_le 0 1 vn vONE (by decide) (csr_ne_small vn hvn 0 (by decide))
    (csr_ne_small vn hvn 1 (by decide)) _ N _
    (fun k B => csr_fr st ord tmp A B ∧ (∀ c ≤ Kk, B.a st c = csr_pre kf N c) ∧
      (∀ c < Kk, B.a tmp c = csr_pre kf N c + csr_cnt kf k c) ∧
      ∀ c < Kk, (List.range' (csr_pre kf N c) (csr_cnt kf k c)).map (fun j => (B.a ord j).toNat) =
          (List.range k).filter (fun i => kf i = c))
    A hN hone (csr_one_ne 0 (by decide)) (csr_one_ne 1 (by decide)) (by omega) ?_ ?_ ?_).mono
    (le_refl _) (fun B hB => ⟨hB.1, hB.2.1, hB.2.2.2⟩)
  · intro k B w h
    exact ⟨⟨csr_fr_setv h.1 0 (by decide) w, h.2⟩, ⟨csr_fr_setv h.1 1 (by decide) w, h.2⟩⟩
  · refine ⟨csr_fr_refl _ _ _ _, hstc, fun c hc => by rw [htmp c hc]; simp [csr_cnt],
      fun c hc => by simp [csr_cnt]⟩
  · intro k hk B hI hi hc ho
    obtain ⟨hfr, hstB, htB, hlB⟩ := hI
    obtain ⟨hk1, hk2⟩ := hkey k hk
    set c0 := kf k with hc0
    have hbk : B.a key k = c0 := by rw [hfr.2.1 key hks hko hkt]; exact hk1
    have hlt : csr_cnt kf k c0 < csr_cnt kf N c0 := by
      have := csr_cnt_mono kf c0 (show k + 1 ≤ N by omega)
      rw [csr_cnt_succ, if_pos rfl] at this; omega
    have hps := csr_pre_succ kf N c0
    have hple := csr_pre_le kf N (c0 + 1)
    refine (csr_ph4_step K key ord tmp B k c0 (csr_pre kf N c0 + csr_cnt kf k c0) hi ho hbk
      (by rw [htB c0 hk2]; push_cast; ring) (by omega) (by omega) (by omega) (by omega)).mono
      (le_refl _) (fun B' hB' => ?_)
    obtain ⟨ha, he, hv⟩ := hB'
    refine ⟨⟨csr_fr_trans hfr ⟨fun x hx => hv x (csr_ne_small x hx 2 (by decide))
        (csr_ne_small x hx 3 (by decide)),
      fun t _ h2 h3 => by
        rw [ha, csr_seta_other _ tmp t _ _ h3, csr_seta_other _ ord t _ _ h2], he⟩,
      fun c hc' => ?_, fun c hc' => ?_, fun c hc' => ?_⟩,
      by rw [hv 0 (by decide) (by decide)]; exact hi, by rw [hv 1 (by decide) (by decide)]; exact hc,
      by rw [hv vONE (csr_one_ne 2 (by decide)) (csr_one_ne 3 (by decide))]; exact ho⟩
    · rw [ha, csr_seta_other _ tmp st _ _ hst, csr_seta_other _ ord st _ _ hso]; exact hstB c hc'
    · rw [ha]; simp only [ISt.seta_a, true_and]
      rw [csr_cnt_succ]
      by_cases hck : c = c0
      · rw [if_pos hck, if_pos hck.symm, hck]; push_cast; ring
      · rw [if_neg hck, if_neg (Ne.symm hck), if_neg (fun h => hot h.1.symm)]
        rw [htB c hc']; simp
    · have hord : ∀ j, j ≠ csr_pre kf N c0 + csr_cnt kf k c0 →
          B'.a ord j = B.a ord j := by
        intro j hj
        rw [ha, csr_seta_other _ tmp ord _ _ hot]; simp only [ISt.seta_a, true_and]
        rw [if_neg hj]
      have hordy : B'.a ord (csr_pre kf N c0 + csr_cnt kf k c0) = k := by
        rw [ha, csr_seta_other _ tmp ord _ _ hot]; simp
      rw [csr_cnt_succ, List.range_succ, List.filter_append]
      by_cases hck : c = c0
      · subst hck
        rw [if_pos rfl, List.range'_concat]
        simp only [List.map_append, List.map_cons, List.map_nil]
        rw [show List.filter (fun i => decide (kf i = kf k)) [k] = [k] by simp]
        congr 1
        · rw [← hlB (kf k) hc']
          apply List.map_congr_left
          intro j hj
          rw [List.mem_range'_1] at hj
          rw [hord j (by omega)]
        · rw [show csr_pre kf N (kf k) + 1 * csr_cnt kf k (kf k) =
            csr_pre kf N (kf k) + csr_cnt kf k (kf k) by ring, hordy]; simp
      · rw [if_neg (Ne.symm hck), Nat.add_zero,
          show List.filter (fun i => decide (kf i = c)) [k] = [] by simp [show ¬kf k = c from fun h => hck h.symm], List.append_nil]
        rw [← hlB c hc']
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range'_1] at hj
        rw [hord j (csr_disj kf N k c c0 j hck hlt (by omega) hj.1 hj.2)]

theorem csr_fr_seta_st {st ord tmp : Fin NA} {A B : ISt} (h : csr_fr st ord tmp A B) (i : ℕ) (w : ℤ) :
    csr_fr st ord tmp A (B.seta st i w) :=
  ⟨fun x hx => by simp only [ISt.seta_v]; exact h.1 x hx,
    fun t h1 h2 h3 => by rw [csr_seta_other _ st t _ _ h1]; exact h.2.1 t h1 h2 h3,
    by simp only [ISt.seta_e]; exact h.2.2⟩

theorem csr_main (K : ℕ) (key st ord tmp : Fin NA) (vn vk : Fin NV) (hvn : 8 ≤ vn.val)
    (hvk : 8 ≤ vk.val) (A : ISt) (N Kk : ℕ) (kf : ℕ → ℕ) (hN : A.v vn = N) (hKk : A.v vk = Kk)
    (hone : A.v vONE = 1) (hkey : ∀ i < N, A.a key i = kf i ∧ kf i < Kk)
    (hroom : 100 + 32 * (N + Kk + 2) + 64 ≤ K) (hks : key ≠ st) (hko : key ≠ ord)
    (hkt : key ≠ tmp) (hst : st ≠ tmp) (hso : st ≠ ord) (hot : ord ≠ tmp) :
    IRuns K (csrProg key st ord tmp vn vk) A
      (Kk * (cC 0 + (30 + 0) + 7) + 10 + (N * (30 + (30 + (1 + (30 + 0))) + 7) + 10 +
        (cC 0 + (cC 0 + (30 + (Kk * (30 + (30 + (1 + (1 + (30 + 0)))) + 7) + 10 +
          (N * (30 + (30 + (30 + (1 + (30 + 0)))) + 7) + 10 + 0)))))))
      (fun B => csr_fr st ord tmp A B ∧ (∀ c ≤ Kk, B.a st c = csr_pre kf N c) ∧
        ∀ c < Kk, (List.range' (csr_pre kf N c) (csr_cnt kf N c)).map (fun j => (B.a ord j).toNat) =
          (List.range N).filter (fun i => kf i = c)) := by
  have o8 : 8 ≤ (vONE : Fin NV).val := by decide
  unfold csrProg
  refine IRuns.seqs_cons (csr_ph1 K st ord tmp vk hvk A Kk hKk hone (by omega) hot hst)
    (fun B1 h1 => ?_)
  obtain ⟨f1, z1⟩ := h1
  refine IRuns.seqs_cons (csr_ph2 K key st ord tmp vn hvn B1 N Kk kf
    (by rw [f1.1 vn hvn]; exact hN) (by rw [f1.1 vONE o8]; exact hone)
    (fun i hi => by rw [f1.2.1 key hks hko hkt]; exact hkey i hi) hroom hks hko hkt z1)
    (fun B2 h2 => ?_)
  obtain ⟨f2, c2⟩ := h2
  have f12 := csr_fr_trans f1 f2
  refine IRuns.seqs_cons (IRuns.setc 2 0 B2 (by simp)) (fun B3 e3 => ?_); subst e3
  refine IRuns.seqs_cons (IRuns.setc 3 0 _ (by simp)) (fun B4 e4 => ?_); subst e4
  refine IRuns.seqs_cons (IRuns.aset st 3 2 _ (by simpa using csr_iwin K 0 (by omega)))
    (fun B5 e5 => ?_); subst e5
  have f5 : csr_fr st ord tmp A (((B2.setv 2 0).setv 3 0).seta st
      ((((B2.setv 2 0).setv 3 0).v 3).toNat) (((B2.setv 2 0).setv 3 0).v 2)) :=
    csr_fr_seta_st (csr_fr_setv (csr_fr_setv f12 2 (by decide) 0) 3 (by decide) 0) _ _
  refine IRuns.seqs_cons (csr_ph3 K st ord tmp vk hvk _ N Kk kf
    (by rw [f5.1 vk hvk]; exact hKk) (by rw [f5.1 vONE o8]; exact hone) hroom hst hso hot
    (by simp) (by simp) (fun c hc => by
      simp only [ISt.seta_a, ISt.setv_a]; rw [if_neg (fun h => hst h.1.symm)]; exact c2 c hc))
    (fun B6 h6 => ?_)
  obtain ⟨f6, s6, t6⟩ := h6
  have f56 := csr_fr_trans f5 f6
  refine IRuns.seqs_cons (csr_ph4 K key st ord tmp vn hvn B6 N Kk kf
    (by rw [f56.1 vn hvn]; exact hN) (by rw [f56.1 vONE o8]; exact hone)
    (fun i hi => by rw [f56.2.1 key hks hko hkt]; exact hkey i hi) hroom hks hko hkt hst hso hot
    s6 t6) (fun B7 h7 => ?_)
  obtain ⟨f7, s7, o7⟩ := h7
  refine (IRuns.seqs_nil _).mono (le_refl _) (fun B e => ?_); subst e
  exact ⟨csr_fr_trans f56 f7, s7, o7⟩

theorem csr_ok : CSRSpec csrProg := by
  intro K key st ord tmp vn vk hnd hvn hvk A N Kk kf hN hKk hone hkey hroom
  unfold Room at hroom
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hks, hko, hkt⟩, ⟨hso, hst⟩, hot⟩ := hnd
  refine (csr_main K key st ord tmp vn vk hvn hvk A N Kk kf hN hKk hone hkey hroom hks hko hkt hst
    hso hot.1).mono (by rw [cC_0]; ring_nf; omega) (fun B hB => ?_)
  obtain ⟨f, s, o⟩ := hB
  refine ⟨csr_fr_Fr f, fun c hc => s c hc, fun c hc => ?_⟩
  rw [s c (by omega), s (c + 1) hc, Int.toNat_natCast, Int.toNat_natCast, csr_pre_succ,
    Nat.add_sub_cancel_left]
  exact o c hc

end ChenCapacityTerminals.Exact.HV

end


