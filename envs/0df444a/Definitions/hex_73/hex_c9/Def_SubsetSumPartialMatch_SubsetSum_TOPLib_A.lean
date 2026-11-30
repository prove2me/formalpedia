-- Prove2me | Definitions.hex_73.hex_c9.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_A
-- name    : SubsetSumPartialMatch_SubsetSum_TOPLib_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:11:47.751839+00:00
-- url     : https://prove2.me/theorems/73c937ca-b555-5be8-a997-84b31278cc65
-- title:
--   Frame-view VM for log-cost RAM: Hoare triples and basic operations
-- statement:
--   Library part A for the composition of Theorem 2.2 (reduction_core).
--
--   It defines a *frame view* of the memory of the logarithmic-cost RAM. For a frame size $K$, cell $(i+1)K+t$ holds entry $i$ of frame $t$; frame $1$ holds registers. On this view it sets up Hoare triples with cost bounds (`VT`), and it proves triples for straight-line register operations, indirect reads and writes, conditionals, while loops, counted `for` loops and subroutine calls of deterministic programs.
--
--   **Formalization Note** All statements are proved. The file contains only infrastructure lemmas for the RAM model of the mission and no mathematical content of the source paper.
-- source:
--   Infrastructure for the proof of Theorem 2.2 (pp. 10-15) of the mission source paper; RAM model of Def_SubsetSumPartialMatch_SubsetSum_RAM

import Mathlib
import Definitions.hex_15.hex_b0.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Sim


namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

/-! ## Frame view of memory -/

/-- The frame view: tag `t`, index `i` (meaningful for `t < K`). -/
def Vm (K : ℕ) (m : ℕ → ℤ) (t i : ℕ) : ℤ := if t < K then m (frameAddr K t i) else 0

def vupd (σ : ℕ → ℕ → ℤ) (t i : ℕ) (v : ℤ) : ℕ → ℕ → ℤ :=
  Function.update σ t (Function.update (σ t) i v)

theorem vupd_apply (σ : ℕ → ℕ → ℤ) (t i : ℕ) (v : ℤ) (t' i' : ℕ) :
    vupd σ t i v t' i' = if t' = t ∧ i' = i then v else σ t' i' := by
  unfold vupd
  by_cases h : t' = t
  · subst h; by_cases h' : i' = i
    · subst h'; simp
    · simp [h', Function.update_of_ne h']
  · simp [h, Function.update_of_ne h]

theorem frameAddr_mod {K t : ℕ} (i : ℕ) (ht : t < K) : frameAddr K t i % K = t := by
  unfold frameAddr; rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht]

theorem frameAddr_div {K t : ℕ} (i : ℕ) (ht : t < K) : frameAddr K t i / K = i + 1 := by
  unfold frameAddr
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht]; simp

theorem frameAddr_eq_iff {K t t' i i' : ℕ} (ht : t < K) (ht' : t' < K) :
    frameAddr K t i = frameAddr K t' i' ↔ t = t' ∧ i = i' := by
  constructor
  · intro h
    have h1 := frameAddr_mod i ht
    have h2 := frameAddr_div i ht
    rw [h, frameAddr_mod i' ht'] at h1
    rw [h, frameAddr_div i' ht'] at h2
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem Vm_update_low {K a : ℕ} (m : ℕ → ℤ) (v : ℤ) (ha : a < K) :
    Vm K (Function.update m a v) = Vm K m := by
  funext t i; unfold Vm; split_ifs
  · rw [Function.update_of_ne (frameAddr_ne_of_lt ha)]
  · rfl

theorem Vm_update_frame {K t : ℕ} (m : ℕ → ℤ) (i : ℕ) (v : ℤ) (ht : t < K) :
    Vm K (Function.update m (frameAddr K t i) v) = vupd (Vm K m) t i v := by
  funext t' i'; rw [vupd_apply]; unfold Vm
  by_cases ht' : t' < K
  · rw [if_pos ht', Function.update_apply]
    by_cases h : t' = t ∧ i' = i
    · rw [if_pos ((frameAddr_eq_iff ht' ht).2 h), if_pos h]
    · rw [if_neg (fun e => h ((frameAddr_eq_iff ht' ht).1 e)), if_neg h, if_pos ht']
  · rw [if_neg ht']
    have : ¬ (t' = t ∧ i' = i) := fun h => ht' (h.1 ▸ ht)
    rw [if_neg this, if_neg ht']

theorem Vm_frame {K t : ℕ} (m : ℕ → ℤ) (i : ℕ) (ht : t < K) :
    m (frameAddr K t i) = Vm K m t i := by unfold Vm; rw [if_pos ht]

/-! ## Cost units -/

/-- The cost unit of a VM operation touching values of total bit length `X`. -/
def Pc (K X : ℕ) : ℕ := (wordLen (K : ℤ) + X + 120) ^ 2

theorem Pc_mono {K X Y : ℕ} (h : X ≤ Y) : Pc K X ≤ Pc K Y := by
  unfold Pc; gcongr

theorem adrLen_le_self (d : ℕ) : adrLen d ≤ d + 1 := by
  unfold adrLen wordLen; simp only [Int.natAbs_natCast]
  have := Nat.size_le.mpr (show d < 2 ^ d from Nat.lt_two_pow_self); omega

theorem wordLen_natCast_le (d : ℕ) : wordLen (d : ℤ) ≤ d + 1 := adrLen_le_self d

theorem wordLen_succ_le' (r : ℕ) : wordLen ((r : ℤ) + 1) ≤ r + 2 := by
  have := wordLen_natCast_le (r + 1); push_cast at this; omega

/-! ## Macros (scratch cells `1 … 9`; cell `0` holds `K`) -/

/-- `cell 1 := frameAddr K 1 r` (address of VM register `r`). -/
def regAddr (r : ℕ) : List Instr :=
  [Instr.const 1 ((r : ℤ) + 1), Instr.mul 1 1 0, Instr.const 5 1, Instr.add 1 1 5]

def ldR (p r : ℕ) : List Instr := regAddr r ++ [Instr.load p 1]

def stR (r p : ℕ) : List Instr := regAddr r ++ [Instr.store 1 p]

/-- `cell 4 := frameAddr K (cell pt) (cell pi)`. -/
def dynAddr (pt pi : ℕ) : List Instr :=
  [Instr.const 5 1, Instr.add 4 pi 5, Instr.mul 4 4 0, Instr.add 4 4 pt]

section Macros
variable (ω : ℕ → Bool) {K : ℕ}

theorem execs_regAddr (r : ℕ) (hr : r < 100) (c : Config) (hK : c.mem 0 = K) :
    (execs (regAddr r) ω c).mem =
      Function.update (Function.update c.mem 5 1) 1 (frameAddr K 1 r : ℤ) ∧
    (execs (regAddr r) ω c).coins = c.coins ∧
    (execs (regAddr r) ω c).cost ≤ c.cost + 2 * Pc K 0 := by
  simp only [regAddr, execs, exec, Config.write, Function.update_apply]
  simp only [show (1 : ℕ) = 5 ↔ False by decide, show (0 : ℕ) = 5 ↔ False by decide,
    show (0 : ℕ) = 1 ↔ False by decide, if_false, if_true, hK]
  refine ⟨?_, trivial, ?_⟩
  · funext a; simp only [Function.update_apply, frameAddr_cast]
    split_ifs <;> first | rfl | (subst_vars; omega) | (push_cast; ring)
  · have h1 := wordLen_succ_le' r
    have h2 := wordLen_mul_le_add ((r : ℤ) + 1) (K : ℤ)
    have h3 := wordLen_add_le (((r : ℤ) + 1) * (K : ℤ)) 1
    have a0 := adrLen_le_self 0
    have a1 := adrLen_le_self 1
    have a5 := adrLen_le_self 5
    simp only [wordLen_one] at h3 ⊢
    have m : wordLen ((r : ℤ) + 1) * wordLen (K : ℤ) ≤ 101 * wordLen (K : ℤ) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold Pc
    nlinarith

theorem frameAddr_ne_low {a t : ℕ} (i : ℕ) (ha : a < K) : frameAddr K t i ≠ a :=
  frameAddr_ne_of_lt ha

theorem sq_ge_lin (A : ℕ) : 120 * (A + 120) ≤ (A + 120) ^ 2 := by nlinarith

theorem wordLen_regAddr_le (r : ℕ) (hr : r < 100) :
    wordLen (((r : ℤ) + 1) * (K : ℤ) + ((1 : ℕ) : ℤ)) ≤ wordLen (K : ℤ) + 104 := by
  have h1 := wordLen_add_le (((r : ℤ) + 1) * (K : ℤ)) 1
  have h2 := wordLen_mul_le_add ((r : ℤ) + 1) (K : ℤ)
  have h3 := wordLen_succ_le' r
  simp only [Nat.cast_one, wordLen_one] at h1 ⊢
  omega

theorem execs_ldR (p r : ℕ) (hr : r < 100) (hp : p < 10) (hp1 : p ≠ 1) (hp5 : p ≠ 5)
    (c : Config) (hK : c.mem 0 = K) (hK10 : 10 ≤ K) :
    (execs (ldR p r) ω c).mem =
      Function.update (Function.update (Function.update c.mem 5 1) 1 (frameAddr K 1 r : ℤ)) p
        (c.mem (frameAddr K 1 r)) ∧
    (execs (ldR p r) ω c).coins = c.coins ∧
    (execs (ldR p r) ω c).cost ≤ c.cost + 3 * Pc K (wordLen (c.mem (frameAddr K 1 r))) := by
  obtain ⟨m1, c1, k1⟩ := execs_regAddr ω r hr c hK
  rw [ldR, execs_append]
  set c' := execs (regAddr r) ω c
  have f1 : frameAddr K 1 r ≠ 1 := frameAddr_ne_low r (by omega)
  have f5 : frameAddr K 1 r ≠ 5 := frameAddr_ne_low r (by omega)
  simp only [execs, exec, Config.write, m1, c1, Function.update_self, Int.natAbs_natCast,
    Function.update_of_ne f1, Function.update_of_ne f5]
  refine ⟨trivial, trivial, ?_⟩
  have h1 := wordLen_regAddr_le (K := K) r hr
  have a1 := adrLen_le_self 1
  have ap := adrLen_le_self p
  rw [frameAddr_cast] at *
  unfold Pc at *
  have hV : (wordLen (K : ℤ) + 0 + 120) ^ 2 ≤ (wordLen (K : ℤ) + wordLen (c.mem (frameAddr K 1 r)) + 120) ^ 2 := by
    gcongr; omega
  have := sq_ge_lin (wordLen (K : ℤ) + wordLen (c.mem (frameAddr K 1 r)))
  omega

theorem execs_stR (r p : ℕ) (hr : r < 100) (hp : p < 10) (hp1 : p ≠ 1) (hp5 : p ≠ 5)
    (c : Config) (hK : c.mem 0 = K) (hK10 : 10 ≤ K) :
    (execs (stR r p) ω c).mem =
      Function.update (Function.update (Function.update c.mem 5 1) 1 (frameAddr K 1 r : ℤ))
        (frameAddr K 1 r) (c.mem p) ∧
    (execs (stR r p) ω c).coins = c.coins ∧
    (execs (stR r p) ω c).cost ≤ c.cost + 3 * Pc K (wordLen (c.mem p)) := by
  obtain ⟨m1, c1, k1⟩ := execs_regAddr ω r hr c hK
  rw [stR, execs_append]
  set c' := execs (regAddr r) ω c
  simp only [execs, exec, Config.write, m1, c1, Function.update_self, Int.natAbs_natCast,
    Function.update_of_ne hp1, Function.update_of_ne hp5]
  refine ⟨trivial, trivial, ?_⟩
  have h1 := wordLen_regAddr_le (K := K) r hr
  have a1 := adrLen_le_self 1
  have ap := adrLen_le_self p
  rw [frameAddr_cast] at *
  unfold Pc at *
  have hV : (wordLen (K : ℤ) + 0 + 120) ^ 2 ≤ (wordLen (K : ℤ) + wordLen (c.mem p) + 120) ^ 2 := by
    gcongr; omega
  have := sq_ge_lin (wordLen (K : ℤ) + wordLen (c.mem p))
  omega

theorem execs_dynAddr (pt pi : ℕ) (h4t : pt ≠ 4) (h5t : pt ≠ 5) (h4i : pi ≠ 4) (h5i : pi ≠ 5)
    (hpt : pt < 10) (hpi : pi < 10) (c : Config) (hK : c.mem 0 = K) :
    (execs (dynAddr pt pi) ω c).mem =
      Function.update (Function.update c.mem 5 1) 4 ((c.mem pi + 1) * K + c.mem pt) ∧
    (execs (dynAddr pt pi) ω c).coins = c.coins ∧
    (execs (dynAddr pt pi) ω c).cost ≤
      c.cost + 3 * Pc K (wordLen (c.mem pt) + wordLen (c.mem pi)) := by
  simp only [dynAddr, execs, exec, Config.write, Function.update_self,
    Function.update_of_ne h4t, Function.update_of_ne h5t, Function.update_of_ne h4i,
    Function.update_of_ne h5i, show (0 : ℕ) ≠ 4 by decide, show (0 : ℕ) ≠ 5 by decide,
    Function.update_of_ne (show (0 : ℕ) ≠ 4 by decide),
    Function.update_of_ne (show (0 : ℕ) ≠ 5 by decide),
    Function.update_of_ne (show (4 : ℕ) ≠ 5 by decide), hK]
  refine ⟨?_, trivial, ?_⟩
  · funext a; simp only [Function.update_apply]; split_ifs <;> first | rfl | (subst_vars; omega)
  · set I := c.mem pi
    set T := c.mem pt
    have h1 := wordLen_add_le I 1
    have h2 := wordLen_mul_le_add (I + 1) (K : ℤ)
    have h3 := wordLen_add_le ((I + 1) * (K : ℤ)) T
    have a4 := adrLen_le_self 4
    have a5 := adrLen_le_self 5
    have a0 := adrLen_le_self 0
    have ai := adrLen_le_self pi
    have at' := adrLen_le_self pt
    simp only [wordLen_one] at h1 ⊢
    unfold Pc
    set W := wordLen (K : ℤ)
    have hm : wordLen (I + 1) * W ≤ (W + (wordLen T + wordLen I) + 120) ^ 2 := by nlinarith
    have := sq_ge_lin (W + (wordLen T + wordLen I))
    omega

end Macros

/-! ## VM triples -/

abbrev St := ℕ → ℕ → ℤ

def CtxM (K : ℕ) (low : ℕ → ℤ) (m : ℕ → ℤ) : Prop :=
  m 0 = K ∧ 1024 ≤ K ∧ ∀ a, 10 ≤ a → a < K → m a = low a

/-- VM-level Hoare triple: precondition and postcondition on the frame view, cost bound as a
function of the initial frame view. -/
def VT (K : ℕ) (low : ℕ → ℤ) (ω : ℕ → Bool) (B : Block) (P : St → Prop) (Q : St → St → Prop)
    (C : St → ℝ) : Prop :=
  Spec ω B (fun c => CtxM K low c.mem ∧ P (Vm K c.mem))
    (fun c c' => CtxM K low c'.mem ∧ Q (Vm K c.mem) (Vm K c'.mem) ∧
      (c'.cost : ℝ) ≤ c.cost + C (Vm K c.mem) ∧ c'.coins = c.coins)

/-- Straight-line instructions that neither jump nor toss a coin. -/
def Plain : Instr → Prop
  | .jump _ => False
  | .jumpPos _ _ => False
  | .rand _ => False
  | _ => True

theorem Plain.nonJump {i : Instr} (h : Plain i) : i.NonJump := by
  cases i <;> simp_all [Plain, Instr.NonJump]

theorem execs_coins_plain {is : List Instr} (h : ∀ i ∈ is, Plain i) (ω : ℕ → Bool) (c : Config) :
    (execs is ω c).coins = c.coins := by
  induction is generalizing c with
  | nil => rfl
  | cons i l ih =>
    rw [execs_cons, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    have hi := h i List.mem_cons_self
    cases i <;> simp_all [Plain, exec, Config.write]

section VT
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem upd_fa {a t : ℕ} {m : ℕ → ℤ} {v : ℤ} (i : ℕ) (h : a < K) :
    Function.update m a v (frameAddr K t i) = m (frameAddr K t i) :=
  Function.update_of_ne (frameAddr_ne_low i h) _ _

theorem CtxM_update_scr {m : ℕ → ℤ} {a : ℕ} (v : ℤ) (h : CtxM K low m) (h1 : 1 ≤ a)
    (h9 : a ≤ 9) : CtxM K low (Function.update m a v) := by
  obtain ⟨h0, hK, hl⟩ := h
  refine ⟨?_, hK, fun b hb hb' => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h0
  · rw [Function.update_of_ne (by omega)]; exact hl b hb hb'

theorem CtxM_update_frame {m : ℕ → ℤ} {t : ℕ} (i : ℕ) (v : ℤ) (h : CtxM K low m) :
    CtxM K low (Function.update m (frameAddr K t i) v) := by
  obtain ⟨h0, hK, hl⟩ := h
  have := le_frameAddr K t i
  refine ⟨?_, hK, fun b hb hb' => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h0
  · rw [Function.update_of_ne (by omega)]; exact hl b hb hb'

theorem VT.conseq {B : Block} {P P' : St → Prop} {Q Q' : St → St → Prop} {C C' : St → ℝ}
    (h : VT K low ω B P Q C) (hP : ∀ σ, P' σ → P σ) (hQ : ∀ σ σ', P' σ → Q σ σ' → Q' σ σ')
    (hC : ∀ σ, P' σ → C σ ≤ C' σ) : VT K low ω B P' Q' C' := by
  refine Spec.conseq h (fun c _ ⟨h1, h2⟩ => ⟨h1, hP _ h2⟩) ?_
  rintro c c' _ _ ⟨_, hp⟩ ⟨h1, h2, h3, h4⟩
  exact ⟨h1, hQ _ _ hp h2, h3.trans (by linarith [hC _ hp]), h4⟩

theorem VT_straight {is : List Instr} (hnj : ∀ i ∈ is, Plain i) {P : St → Prop}
    {Q : St → St → Prop} {C : St → ℝ}
    (h : ∀ c : Config, CtxM K low c.mem → P (Vm K c.mem) →
      CtxM K low (execs is ω c).mem ∧ Q (Vm K c.mem) (Vm K (execs is ω c).mem) ∧
        ((execs is ω c).cost : ℝ) ≤ c.cost + C (Vm K c.mem)) :
    VT K low ω (Block.straight is) P Q C := by
  refine Spec.conseq (spec_straight ω is (fun i hi => (hnj i hi).nonJump)) (fun _ _ _ => trivial) ?_
  rintro c c' _ _ ⟨h1, h2⟩ rfl
  obtain ⟨a, b, d⟩ := h c h1 h2
  exact ⟨a, b, d, execs_coins_plain hnj ω c⟩

theorem VT_seq {B₁ B₂ : Block} {P₁ P₂ : St → Prop} {Q₁ Q₂ : St → St → Prop} {C₁ C₂ : St → ℝ}
    (h₁ : VT K low ω B₁ P₁ Q₁ C₁) (h₂ : VT K low ω B₂ P₂ Q₂ C₂)
    (hmid : ∀ σ σ', P₁ σ → Q₁ σ σ' → P₂ σ') (C : St → ℝ)
    (hC : ∀ σ σ', P₁ σ → Q₁ σ σ' → C₁ σ + C₂ σ' ≤ C σ) :
    VT K low ω (B₁.seq B₂) P₁ (fun σ σ'' => ∃ σ', Q₁ σ σ' ∧ Q₂ σ' σ'') C := by
  refine Spec.conseq (spec_seq h₁ h₂ (fun c c' _ _ ⟨_, hp⟩ ⟨h1, h2, _⟩ => ⟨h1, hmid _ _ hp h2⟩))
    (fun _ _ h => h) ?_
  rintro c c'' _ _ ⟨_, hp⟩ ⟨c', _, ⟨_, q1, k1, o1⟩, ⟨h2, q2, k2, o2⟩⟩
  exact ⟨h2, ⟨_, q1, q2⟩, by linarith [hC _ _ hp q1], o2.trans o1⟩

/-! ### Primitives -/

/-- `R r := v`. -/
def pSet (r : ℕ) (v : ℤ) : List Instr := [Instr.const 2 v] ++ stR r 2

theorem nonJump_pSet (r : ℕ) (v : ℤ) : ∀ i ∈ pSet r v, Plain i := by
  simp [pSet, stR, regAddr, Plain]

theorem VT_pSet (r : ℕ) (v : ℤ) (hr : r < 100) :
    VT K low ω (Block.straight (pSet r v)) (fun _ => True) (fun σ σ' => σ' = vupd σ 1 r v)
      (fun _ => 4 * Pc K (wordLen v)) := by
  apply VT_straight (nonJump_pSet r v)
  intro c hc _
  have h0 := hc.1
  have hK := hc.2.1
  rw [pSet, execs_append]
  simp only [execs_cons, execs_nil]
  set c1 := exec (Instr.const 2 v) ω c
  have e1 : c1.mem = Function.update c.mem 2 v := rfl
  have e1c : c1.cost = c.cost + (1 + adrLen 2 + wordLen v) := rfl
  have hc1 : CtxM K low c1.mem := by rw [e1]; exact CtxM_update_scr v hc (by norm_num) (by norm_num)
  obtain ⟨m2, _, k2⟩ := execs_stR ω r 2 hr (by norm_num) (by norm_num) (by norm_num) c1
    hc1.1 (by omega)
  rw [m2]
  have hv : c1.mem 2 = v := by rw [e1]; simp
  refine ⟨CtxM_update_frame _ _ (CtxM_update_scr _ (CtxM_update_scr _ hc1 (by norm_num)
    (by norm_num)) (by norm_num) (by norm_num)), ?_, ?_⟩
  · rw [Vm_update_frame _ _ _ (by omega), Vm_update_low _ _ (by omega),
      Vm_update_low _ _ (by omega), hv, e1, Vm_update_low _ _ (by omega)]
  · rw [hv] at k2
    have a2 := adrLen_le_self 2
    have := sq_ge_lin (wordLen (K : ℤ) + wordLen v)
    have : (c1.cost : ℝ) ≤ c.cost + Pc K (wordLen v) := by
      rw [e1c]; push_cast; unfold Pc; exact_mod_cast (by omega)
    have : ((execs (stR r 2) ω c1).cost : ℝ) ≤ c1.cost + 3 * Pc K (wordLen v) := by
      exact_mod_cast k2
    linarith

/-- `R r := R a ⋆ R b`. -/
def pBin (mk : ℕ → ℕ → ℕ → Instr) (r a b : ℕ) : List Instr :=
  ldR 2 a ++ ldR 3 b ++ [mk 2 2 3] ++ stR r 2

theorem nonJump_pBin (mk : ℕ → ℕ → ℕ → Instr) (hnj : Plain (mk 2 2 3)) (r a b : ℕ) :
    ∀ i ∈ pBin mk r a b, Plain i := by
  simp only [pBin, ldR, stR, regAddr, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    hnj, trivial, trivial, trivial, trivial, trivial⟩

theorem VT_pBin (mk : ℕ → ℕ → ℕ → Instr) (f : ℤ → ℤ → ℤ) (hnj : Plain (mk 2 2 3))
    (hex : ∀ c : Config, ∃ k, exec (mk 2 2 3) ω c = c.write 2 (f (c.mem 2) (c.mem 3)) k ∧
      k ≤ Pc K (wordLen (c.mem 2) + wordLen (c.mem 3)))
    (hf : ∀ x y, wordLen (f x y) ≤ wordLen x + wordLen y) (r a b : ℕ) (hr : r < 100)
    (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pBin mk r a b)) (fun _ => True)
      (fun σ σ' => σ' = vupd σ 1 r (f (σ 1 a) (σ 1 b)))
      (fun σ => 10 * Pc K (wordLen (σ 1 a) + wordLen (σ 1 b))) := by
  apply VT_straight (nonJump_pBin mk hnj r a b)
  intro c hc _
  have h0 := hc.1
  have hK := hc.2.1
  rw [pBin, execs_append, execs_append, execs_append]
  obtain ⟨m1, _, k1⟩ := execs_ldR ω 2 a ha (by norm_num) (by norm_num) (by norm_num) c
    h0 (by omega)
  set c1 := execs (ldR 2 a) ω c
  have hc1 : CtxM K low c1.mem := by
    rw [m1]; exact CtxM_update_scr _ (CtxM_update_scr _ (CtxM_update_scr _ hc (by norm_num)
      (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  obtain ⟨m2, _, k2⟩ := execs_ldR ω 3 b hb (by norm_num) (by norm_num) (by norm_num) c1
    hc1.1 (by omega)
  set c2 := execs (ldR 3 b) ω c1
  have hc2 : CtxM K low c2.mem := by
    rw [m2]; exact CtxM_update_scr _ (CtxM_update_scr _ (CtxM_update_scr _ hc1 (by norm_num)
      (by norm_num)) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
  obtain ⟨k, e3, hk⟩ := hex c2
  simp only [execs_cons, execs_nil]
  rw [e3]
  set c3 := c2.write 2 (f (c2.mem 2) (c2.mem 3)) k
  have m3 : c3.mem = Function.update c2.mem 2 (f (c2.mem 2) (c2.mem 3)) := rfl
  have k3 : c3.cost = c2.cost + k := rfl
  have hc3 : CtxM K low c3.mem := by
    rw [m3]; exact CtxM_update_scr _ hc2 (by norm_num) (by norm_num)
  obtain ⟨m4, _, k4⟩ := execs_stR ω r 2 hr (by norm_num) (by norm_num) (by norm_num) c3
    hc3.1 (by omega)
  have v2 : c2.mem 2 = Vm K c.mem 1 a := by
    rw [m2, m1, ← Vm_frame _ _ (by omega)]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have v3 : c2.mem 3 = Vm K c.mem 1 b := by
    rw [m2, m1, ← Vm_frame _ _ (by omega)]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, upd_fa]
  have v32 : c3.mem 2 = f (Vm K c.mem 1 a) (Vm K c.mem 1 b) := by
    rw [m3, v2, v3]; simp
  rw [m4]
  refine ⟨CtxM_update_frame _ _ (CtxM_update_scr _ (CtxM_update_scr _ hc3 (by norm_num)
    (by norm_num)) (by norm_num) (by norm_num)), ?_, ?_⟩
  · rw [Vm_update_frame _ _ _ (by omega), Vm_update_low _ _ (by omega),
      Vm_update_low _ _ (by omega), v32, m3, Vm_update_low _ _ (by omega), m2,
      Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega),
      m1, Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega)]
  · rw [v32] at k4
    rw [v2, v3] at hk
    rw [Vm_frame c.mem a (show 1 < K by omega)] at k1
    have e2 : c1.mem (frameAddr K 1 b) = Vm K c.mem 1 b := by
      rw [m1, ← Vm_frame _ _ (by omega)]
      simp (disch := omega) only [Function.update_self, Function.update_of_ne, upd_fa]
    rw [e2] at k2
    set X := wordLen (Vm K c.mem 1 a)
    set Y := wordLen (Vm K c.mem 1 b)
    have p1 : Pc K X ≤ Pc K (X + Y) := Pc_mono (by omega)
    have p2 : Pc K Y ≤ Pc K (X + Y) := Pc_mono (by omega)
    have p3 : Pc K (wordLen (f (Vm K c.mem 1 a) (Vm K c.mem 1 b))) ≤ Pc K (X + Y) :=
      Pc_mono (hf _ _)
    have : (c3.cost : ℕ) + 3 * Pc K (wordLen (f (Vm K c.mem 1 a) (Vm K c.mem 1 b))) ≤
        c.cost + 10 * Pc K (X + Y) := by
      rw [k3]; omega
    have : (execs (stR r 2) ω c3).cost ≤ c.cost + 10 * Pc K (X + Y) := by omega
    exact_mod_cast this

theorem small_le_Pc (X n : ℕ) (h : n ≤ X + 120) : n ≤ Pc K X := by
  unfold Pc
  have := sq_ge_lin (wordLen (K : ℤ) + X)
  nlinarith

theorem hex_add : ∀ c : Config, ∃ k, exec (Instr.add 2 2 3) ω c =
    c.write 2 (c.mem 2 + c.mem 3) k ∧ k ≤ Pc K (wordLen (c.mem 2) + wordLen (c.mem 3)) := by
  intro c; refine ⟨_, rfl, ?_⟩
  have := adrLen_le_self 2; have := adrLen_le_self 3
  apply small_le_Pc; omega

theorem hex_sub : ∀ c : Config, ∃ k, exec (Instr.sub 2 2 3) ω c =
    c.write 2 (c.mem 2 - c.mem 3) k ∧ k ≤ Pc K (wordLen (c.mem 2) + wordLen (c.mem 3)) := by
  intro c; refine ⟨_, rfl, ?_⟩
  have := adrLen_le_self 2; have := adrLen_le_self 3
  apply small_le_Pc; omega

theorem lin_le_Pc (X n : ℕ) (h : n ≤ wordLen (K : ℤ) + X + 120) : n ≤ Pc K X := by
  unfold Pc
  have := sq_ge_lin (wordLen (K : ℤ) + X)
  nlinarith

theorem mul_le_Pc (x y n : ℕ) (h : n ≤ 20) : n + x * y ≤ Pc K (x + y) := by
  unfold Pc
  set W := wordLen (K : ℤ)
  have : x * y ≤ (W + (x + y)) * (W + (x + y)) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem hex_mul : ∀ c : Config, ∃ k, exec (Instr.mul 2 2 3) ω c =
    c.write 2 (c.mem 2 * c.mem 3) k ∧ k ≤ Pc K (wordLen (c.mem 2) + wordLen (c.mem 3)) := by
  intro c; refine ⟨_, rfl, ?_⟩
  have := adrLen_le_self 2; have := adrLen_le_self 3
  have := mul_le_Pc (K := K) (wordLen (c.mem 2)) (wordLen (c.mem 3))
    (1 + adrLen 2 + adrLen 2 + adrLen 3) (by omega)
  simpa only [add_assoc] using this

theorem hex_div : ∀ c : Config, ∃ k, exec (Instr.div 2 2 3) ω c =
    c.write 2 (c.mem 2 / c.mem 3) k ∧ k ≤ Pc K (wordLen (c.mem 2) + wordLen (c.mem 3)) := by
  intro c; refine ⟨_, rfl, ?_⟩
  have := adrLen_le_self 2; have := adrLen_le_self 3
  have := mul_le_Pc (K := K) (wordLen (c.mem 2)) (wordLen (c.mem 3))
    (1 + adrLen 2 + adrLen 2 + adrLen 3) (by omega)
  simpa only [add_assoc] using this

theorem hex_mod : ∀ c : Config, ∃ k, exec (Instr.mod 2 2 3) ω c =
    c.write 2 (c.mem 2 % c.mem 3) k ∧ k ≤ Pc K (wordLen (c.mem 2) + wordLen (c.mem 3)) := by
  intro c; refine ⟨_, rfl, ?_⟩
  have := adrLen_le_self 2; have := adrLen_le_self 3
  have := mul_le_Pc (K := K) (wordLen (c.mem 2)) (wordLen (c.mem 3))
    (1 + adrLen 2 + adrLen 2 + adrLen 3) (by omega)
  simpa only [add_assoc] using this

def pAdd (r a b : ℕ) := pBin Instr.add r a b
def pSub (r a b : ℕ) := pBin Instr.sub r a b
def pMul (r a b : ℕ) := pBin Instr.mul r a b
def pDiv (r a b : ℕ) := pBin Instr.div r a b
def pMod (r a b : ℕ) := pBin Instr.mod r a b

theorem VT_pAdd (r a b : ℕ) (hr : r < 100) (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pAdd r a b)) (fun _ => True)
      (fun σ σ' => σ' = vupd σ 1 r (σ 1 a + σ 1 b))
      (fun σ => 10 * Pc K (wordLen (σ 1 a) + wordLen (σ 1 b))) :=
  VT_pBin Instr.add (· + ·) trivial hex_add wordLen_add_le r a b hr ha hb

theorem VT_pSub (r a b : ℕ) (hr : r < 100) (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pSub r a b)) (fun _ => True)
      (fun σ σ' => σ' = vupd σ 1 r (σ 1 a - σ 1 b))
      (fun σ => 10 * Pc K (wordLen (σ 1 a) + wordLen (σ 1 b))) :=
  VT_pBin Instr.sub (· - ·) trivial hex_sub wordLen_sub_le r a b hr ha hb

theorem VT_pMul (r a b : ℕ) (hr : r < 100) (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pMul r a b)) (fun _ => True)
      (fun σ σ' => σ' = vupd σ 1 r (σ 1 a * σ 1 b))
      (fun σ => 10 * Pc K (wordLen (σ 1 a) + wordLen (σ 1 b))) :=
  VT_pBin Instr.mul (· * ·) trivial hex_mul wordLen_mul_le_add r a b hr ha hb

theorem VT_pDiv (r a b : ℕ) (hr : r < 100) (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pDiv r a b)) (fun _ => True)
      (fun σ σ' => σ' = vupd σ 1 r (σ 1 a / σ 1 b))
      (fun σ => 10 * Pc K (wordLen (σ 1 a) + wordLen (σ 1 b))) :=
  VT_pBin Instr.div (· / ·) trivial hex_div
    (fun x y => (wordLen_div_le x y).trans (Nat.le_add_right _ _)) r a b hr ha hb

theorem VT_pMod (r a b : ℕ) (hr : r < 100) (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pMod r a b)) (fun _ => True)
      (fun σ σ' => σ' = vupd σ 1 r (σ 1 a % σ 1 b))
      (fun σ => 10 * Pc K (wordLen (σ 1 a) + wordLen (σ 1 b))) :=
  VT_pBin Instr.mod (· % ·) trivial hex_mod
    (fun x y => (wordLen_mod_le x y).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)))
    r a b hr ha hb

theorem CtxM_ldR {m m' : ℕ → ℤ} {p : ℕ} (v w : ℤ) (h : CtxM K low m) (hp : 1 ≤ p) (hp9 : p ≤ 9)
    (e : m' = Function.update (Function.update (Function.update m 5 1) 1 w) p v) :
    CtxM K low m' := by
  rw [e]; exact CtxM_update_scr _ (CtxM_update_scr _ (CtxM_update_scr _ h (by norm_num)
      (by norm_num)) (by norm_num) (by norm_num)) hp hp9

theorem natAbs_addr {X Y : ℤ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    ((Y + 1) * (K : ℤ) + X).natAbs = frameAddr K X.toNat Y.toNat := by
  rw [← natAbs_frameAddr, Int.toNat_of_nonneg hX, Int.toNat_of_nonneg hY]

/-- `R r := M[R x][R y]`. -/
def pRd (r x y : ℕ) : List Instr := ldR 2 x ++ ldR 3 y ++ dynAddr 2 3 ++ [Instr.load 2 4] ++ stR r 2

theorem VT_pRd (r x y : ℕ) (hr : r < 100) (hx : x < 100) (hy : y < 100) :
    VT K low ω (Block.straight (pRd r x y))
      (fun σ => 0 ≤ σ 1 x ∧ σ 1 x < K ∧ 0 ≤ σ 1 y)
      (fun σ σ' => σ' = vupd σ 1 r (σ (σ 1 x).toNat (σ 1 y).toNat))
      (fun σ => 14 * Pc K (wordLen (σ 1 x) + wordLen (σ 1 y) +
        wordLen (σ (σ 1 x).toNat (σ 1 y).toNat))) := by
  apply VT_straight (by simp [pRd, ldR, stR, regAddr, dynAddr, Plain])
  intro c hc ⟨hX0, hXK, hY0⟩
  have h0 := hc.1
  have hK := hc.2.1
  rw [pRd, execs_append, execs_append, execs_append, execs_append]
  obtain ⟨m1, _, k1⟩ := execs_ldR ω 2 x hx (by norm_num) (by norm_num) (by norm_num) c
    h0 (by omega)
  set c1 := execs (ldR 2 x) ω c
  have hc1 : CtxM K low c1.mem := CtxM_ldR _ _ hc (by norm_num) (by norm_num) m1
  obtain ⟨m2, _, k2⟩ := execs_ldR ω 3 y hy (by norm_num) (by norm_num) (by norm_num) c1
    hc1.1 (by omega)
  set c2 := execs (ldR 3 y) ω c1
  have hc2 : CtxM K low c2.mem := CtxM_ldR _ _ hc1 (by norm_num) (by norm_num) m2
  set X := Vm K c.mem 1 x
  set Y := Vm K c.mem 1 y
  have v2 : c2.mem 2 = X := by
    rw [m2, m1]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    exact Vm_frame _ _ (by omega)
  have e1y : c1.mem (frameAddr K 1 y) = Y := by
    rw [m1]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, upd_fa]
    exact Vm_frame _ _ (by omega)
  have v3 : c2.mem 3 = Y := by
    rw [m2, e1y]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  obtain ⟨m3, _, k3⟩ := execs_dynAddr ω 2 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) c2 hc2.1
  set c3 := execs (dynAddr 2 3) ω c2
  have hc3 : CtxM K low c3.mem := by
    rw [m3]; exact CtxM_update_scr _ (CtxM_update_scr _ hc2 (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
  rw [v2, v3] at m3 k3
  simp only [execs_cons, execs_nil]
  set c4 := exec (Instr.load 2 4) ω c3
  have hXt : X.toNat < K := by omega
  have hframe : c3.mem (frameAddr K X.toNat Y.toNat) = Vm K c.mem X.toNat Y.toNat := by
    rw [m3, m2, m1]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, upd_fa]
    exact Vm_frame _ _ hXt
  have c34 : c3.mem 4 = (Y + 1) * K + X := by rw [m3]; simp
  set V := Vm K c.mem X.toNat Y.toNat
  have m4 : c4.mem = Function.update c3.mem 2 V := by
    show Function.update c3.mem 2 (c3.mem (c3.mem 4).natAbs) = _
    rw [c34, natAbs_addr hX0 hY0, hframe]
  have k4 : c4.cost = c3.cost + (1 + adrLen 2 + adrLen 4 + wordLen ((Y + 1) * K + X) + wordLen V) := by
    show c3.cost + (1 + adrLen 2 + adrLen 4 + wordLen (c3.mem 4) +
      wordLen (c3.mem (c3.mem 4).natAbs)) = _
    rw [c34, natAbs_addr hX0 hY0, hframe]
  have hc4 : CtxM K low c4.mem := by rw [m4]; exact CtxM_update_scr _ hc3 (by norm_num) (by norm_num)
  obtain ⟨m5, _, k5⟩ := execs_stR ω r 2 hr (by norm_num) (by norm_num) (by norm_num) c4
    hc4.1 (by omega)
  have v42 : c4.mem 2 = V := by rw [m4]; simp
  rw [m5]
  refine ⟨CtxM_update_frame _ _ (CtxM_update_scr _ (CtxM_update_scr _ hc4 (by norm_num)
    (by norm_num)) (by norm_num) (by norm_num)), ?_, ?_⟩
  · rw [Vm_update_frame _ _ _ (by omega), Vm_update_low _ _ (by omega),
      Vm_update_low _ _ (by omega), v42, m4, Vm_update_low _ _ (by omega), m3,
      Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega), m2,
      Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega),
      m1, Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega)]
  · rw [v42] at k5
    rw [Vm_frame c.mem x (show 1 < K by omega)] at k1
    change _ ≤ _ + 3 * Pc K (wordLen X) at k1
    rw [e1y] at k2
    have hw1 := wordLen_add_le Y 1
    have hw2 := wordLen_mul_le_add (Y + 1) (K : ℤ)
    have hw3 := wordLen_add_le ((Y + 1) * (K : ℤ)) X
    simp only [wordLen_one] at hw1
    have a2 := adrLen_le_self 2
    have a4 := adrLen_le_self 4
    set S := wordLen X + wordLen Y + wordLen V
    have p1 : Pc K (wordLen X) ≤ Pc K S := Pc_mono (by omega)
    have p2 : Pc K (wordLen Y) ≤ Pc K S := Pc_mono (by omega)
    have p3 : Pc K (wordLen X + wordLen Y) ≤ Pc K S := Pc_mono (by omega)
    have p4 : Pc K (wordLen V) ≤ Pc K S := Pc_mono (by omega)
    have p5 : 1 + adrLen 2 + adrLen 4 + wordLen ((Y + 1) * K + X) + wordLen V ≤ Pc K S := by
      apply lin_le_Pc; omega
    have : (execs (stR r 2) ω c4).cost ≤ c.cost + 14 * Pc K S := by omega
    exact_mod_cast this

/-- `M[R x][R y] := R s`. -/
def pWr (x y s : ℕ) : List Instr :=
  ldR 2 x ++ ldR 3 y ++ ldR 6 s ++ dynAddr 2 3 ++ [Instr.store 4 6]

theorem VT_pWr (x y s : ℕ) (hx : x < 100) (hy : y < 100) (hs : s < 100) :
    VT K low ω (Block.straight (pWr x y s))
      (fun σ => 0 ≤ σ 1 x ∧ σ 1 x < K ∧ 0 ≤ σ 1 y)
      (fun σ σ' => σ' = vupd σ (σ 1 x).toNat (σ 1 y).toNat (σ 1 s))
      (fun σ => 14 * Pc K (wordLen (σ 1 x) + wordLen (σ 1 y) + wordLen (σ 1 s))) := by
  apply VT_straight (by simp [pWr, ldR, stR, regAddr, dynAddr, Plain])
  intro c hc ⟨hX0, hXK, hY0⟩
  have h0 := hc.1
  have hK := hc.2.1
  rw [pWr, execs_append, execs_append, execs_append, execs_append]
  obtain ⟨m1, _, k1⟩ := execs_ldR ω 2 x hx (by norm_num) (by norm_num) (by norm_num) c
    h0 (by omega)
  set c1 := execs (ldR 2 x) ω c
  have hc1 : CtxM K low c1.mem := CtxM_ldR _ _ hc (by norm_num) (by norm_num) m1
  obtain ⟨m2, _, k2⟩ := execs_ldR ω 3 y hy (by norm_num) (by norm_num) (by norm_num) c1
    hc1.1 (by omega)
  set c2 := execs (ldR 3 y) ω c1
  have hc2 : CtxM K low c2.mem := CtxM_ldR _ _ hc1 (by norm_num) (by norm_num) m2
  obtain ⟨m2', _, k2'⟩ := execs_ldR ω 6 s hs (by norm_num) (by norm_num) (by norm_num) c2
    hc2.1 (by omega)
  set c2' := execs (ldR 6 s) ω c2
  have hc2' : CtxM K low c2'.mem := CtxM_ldR _ _ hc2 (by norm_num) (by norm_num) m2'
  set X := Vm K c.mem 1 x
  set Y := Vm K c.mem 1 y
  set S := Vm K c.mem 1 s
  have e1y : c1.mem (frameAddr K 1 y) = Y := by
    rw [m1]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, upd_fa]
    exact Vm_frame _ _ (by omega)
  have e2s : c2.mem (frameAddr K 1 s) = S := by
    rw [m2, m1]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne, upd_fa]
    exact Vm_frame _ _ (by omega)
  have v2 : c2'.mem 2 = X := by
    rw [m2', m2, m1]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    exact Vm_frame _ _ (by omega)
  have v3 : c2'.mem 3 = Y := by
    rw [m2', m2, e1y]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  have v6 : c2'.mem 6 = S := by
    rw [m2', e2s]; simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  obtain ⟨m3, _, k3⟩ := execs_dynAddr ω 2 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) c2' hc2'.1
  set c3 := execs (dynAddr 2 3) ω c2'
  have hc3 : CtxM K low c3.mem := by
    rw [m3]; exact CtxM_update_scr _ (CtxM_update_scr _ hc2' (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
  rw [v2, v3] at m3 k3
  simp only [execs_cons, execs_nil]
  have hXt : X.toNat < K := by omega
  have c34 : c3.mem 4 = (Y + 1) * K + X := by rw [m3]; simp
  have c36 : c3.mem 6 = S := by rw [m3, ← v6]; simp
  have m4 : (exec (Instr.store 4 6) ω c3).mem =
      Function.update c3.mem (frameAddr K X.toNat Y.toNat) S := by
    show Function.update c3.mem (c3.mem 4).natAbs (c3.mem 6) = _
    rw [c34, natAbs_addr hX0 hY0, c36]
  have k4 : (exec (Instr.store 4 6) ω c3).cost =
      c3.cost + (1 + adrLen 4 + adrLen 6 + wordLen ((Y + 1) * K + X) + wordLen S) := by
    show c3.cost + (1 + adrLen 4 + adrLen 6 + wordLen (c3.mem 4) + wordLen (c3.mem 6)) = _
    rw [c34, c36]
  rw [m4]
  refine ⟨CtxM_update_frame _ _ hc3, ?_, ?_⟩
  · rw [Vm_update_frame _ _ _ hXt, m3, Vm_update_low _ _ (by omega),
      Vm_update_low _ _ (by omega), m2', Vm_update_low _ _ (by omega),
      Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega), m2,
      Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega),
      m1, Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega)]
  · rw [Vm_frame c.mem x (show 1 < K by omega)] at k1
    rw [e1y] at k2
    rw [e2s] at k2'
    have hw1 := wordLen_add_le Y 1
    have hw2 := wordLen_mul_le_add (Y + 1) (K : ℤ)
    have hw3 := wordLen_add_le ((Y + 1) * (K : ℤ)) X
    simp only [wordLen_one] at hw1
    have a6 := adrLen_le_self 6
    have a4 := adrLen_le_self 4
    set T := wordLen X + wordLen Y + wordLen S
    have p1 : Pc K (wordLen X) ≤ Pc K T := Pc_mono (by omega)
    have p1' : Pc K (wordLen (Vm K c.mem 1 x)) ≤ Pc K T := p1
    have p2 : Pc K (wordLen Y) ≤ Pc K T := Pc_mono (by omega)
    have p3 : Pc K (wordLen X + wordLen Y) ≤ Pc K T := Pc_mono (by omega)
    have p4 : Pc K (wordLen S) ≤ Pc K T := Pc_mono (by omega)
    have p5 : 1 + adrLen 4 + adrLen 6 + wordLen ((Y + 1) * K + X) + wordLen S ≤ Pc K T := by
      apply lin_le_Pc; omega
    have : (exec (Instr.store 4 6) ω c3).cost ≤ c.cost + 14 * Pc K T := by omega
    exact_mod_cast this

/-- `R r := mem[R x]` (a low cell). -/
def pPhys (r x : ℕ) : List Instr := ldR 2 x ++ [Instr.load 2 2] ++ stR r 2

theorem VT_pPhys (r x : ℕ) (hr : r < 100) (hx : x < 100) :
    VT K low ω (Block.straight (pPhys r x))
      (fun σ => 10 ≤ σ 1 x ∧ σ 1 x < K)
      (fun σ σ' => σ' = vupd σ 1 r (low (σ 1 x).toNat))
      (fun σ => 7 * Pc K (wordLen (σ 1 x) + wordLen (low (σ 1 x).toNat))) := by
  apply VT_straight (by simp [pPhys, ldR, stR, regAddr, Plain])
  intro c hc ⟨hX0, hXK⟩
  have h0 := hc.1
  have hK := hc.2.1
  rw [pPhys, execs_append, execs_append]
  obtain ⟨m1, _, k1⟩ := execs_ldR ω 2 x hx (by norm_num) (by norm_num) (by norm_num) c
    h0 (by omega)
  set c1 := execs (ldR 2 x) ω c
  have hc1 : CtxM K low c1.mem := CtxM_ldR _ _ hc (by norm_num) (by norm_num) m1
  set X := Vm K c.mem 1 x
  have v2 : c1.mem 2 = X := by
    rw [m1]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
    exact Vm_frame _ _ (by omega)
  simp only [execs_cons, execs_nil]
  set c2 := exec (Instr.load 2 2) ω c1
  have hlow : c1.mem X.toNat = low X.toNat := hc1.2.2 _ (by omega) (by omega)
  set V := low X.toNat
  have hXn : (X.natAbs : ℕ) = X.toNat := by omega
  have m2 : c2.mem = Function.update c1.mem 2 V := by
    show Function.update c1.mem 2 (c1.mem (c1.mem 2).natAbs) = _
    rw [v2, hXn, hlow]
  have k2 : c2.cost = c1.cost + (1 + adrLen 2 + adrLen 2 + wordLen X + wordLen V) := by
    show c1.cost + (1 + adrLen 2 + adrLen 2 + wordLen (c1.mem 2) +
      wordLen (c1.mem (c1.mem 2).natAbs)) = _
    rw [v2, hXn, hlow]
  have hc2 : CtxM K low c2.mem := by rw [m2]; exact CtxM_update_scr _ hc1 (by norm_num) (by norm_num)
  obtain ⟨m3, _, k3⟩ := execs_stR ω r 2 hr (by norm_num) (by norm_num) (by norm_num) c2
    hc2.1 (by omega)
  have v22 : c2.mem 2 = V := by rw [m2]; simp
  rw [m3]
  refine ⟨CtxM_update_frame _ _ (CtxM_update_scr _ (CtxM_update_scr _ hc2 (by norm_num)
    (by norm_num)) (by norm_num) (by norm_num)), ?_, ?_⟩
  · rw [Vm_update_frame _ _ _ (by omega), Vm_update_low _ _ (by omega),
      Vm_update_low _ _ (by omega), v22, m2, Vm_update_low _ _ (by omega), m1,
      Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega)]
  · rw [v22] at k3
    rw [Vm_frame c.mem x (show 1 < K by omega)] at k1
    change _ ≤ _ + 3 * Pc K (wordLen X) at k1
    have a2 := adrLen_le_self 2
    set T := wordLen X + wordLen V
    have p1 : Pc K (wordLen X) ≤ Pc K T := Pc_mono (by omega)
    have p4 : Pc K (wordLen V) ≤ Pc K T := Pc_mono (by omega)
    have p5 : 1 + adrLen 2 + adrLen 2 + wordLen X + wordLen V ≤ Pc K T := by
      apply small_le_Pc; omega
    have : (execs (stR r 2) ω c2).cost ≤ c.cost + 7 * Pc K T := by omega
    exact_mod_cast this

/-! ### Control -/

theorem execs_test (r : ℕ) (hr : r < 100) (c : Config) (hc : CtxM K low c.mem) :
    CtxM K low (execs (ldR 9 r) ω c).mem ∧
    Vm K (execs (ldR 9 r) ω c).mem = Vm K c.mem ∧
    (execs (ldR 9 r) ω c).mem 9 = Vm K c.mem 1 r ∧
    (execs (ldR 9 r) ω c).cost ≤ c.cost + 3 * Pc K (wordLen (Vm K c.mem 1 r)) := by
  have hK := hc.2.1
  obtain ⟨m1, _, k1⟩ := execs_ldR ω 9 r hr (by norm_num) (by norm_num) (by norm_num) c
    hc.1 (by omega)
  rw [Vm_frame c.mem r (show 1 < K by omega)] at m1 k1
  refine ⟨CtxM_ldR _ _ hc (by norm_num) (by norm_num) m1, ?_, ?_, k1⟩
  · rw [m1, Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega),
      Vm_update_low _ _ (by omega)]
  · rw [m1]; simp

theorem testCost_le (c : Config) : testCost 9 c ≤ Pc K (wordLen (c.mem 9)) := by
  unfold testCost; have := adrLen_le_self 9; apply lin_le_Pc; omega

theorem spec_straight_pre (is : List Instr) (h : ∀ i ∈ is, i.NonJump) (pre : Config → Prop) :
    Spec ω (Block.straight is) pre
      (fun c c' => c' = { execs is ω c with pc := 0 } ∧ pre c) :=
  (spec_straight ω is h).conseq (fun _ _ _ => trivial) (fun _ _ _ _ hp e => ⟨e, hp⟩)

/-- `if R r > 0 then B₁ else B₂`. -/
def vIte (r : ℕ) (B₁ B₂ : Block) : Block := (Block.straight (ldR 9 r)).seq (Block.ite 9 B₁ B₂)

theorem nonJump_ldR (p r : ℕ) : ∀ i ∈ ldR p r, i.NonJump := by
  simp [ldR, regAddr, Instr.NonJump]

theorem plain_ldR (p r : ℕ) : ∀ i ∈ ldR p r, Plain i := by
  simp [ldR, regAddr, Plain]

theorem VT_ite {r : ℕ} (hr : r < 100) {B₁ B₂ : Block} {P P₁ P₂ : St → Prop} {Q₁ Q₂ : St → St → Prop}
    {C₁ C₂ : St → ℝ} (h₁ : VT K low ω B₁ P₁ Q₁ C₁) (h₂ : VT K low ω B₂ P₂ Q₂ C₂)
    (hp₁ : ∀ σ, P σ → 0 < σ 1 r → P₁ σ) (hp₂ : ∀ σ, P σ → σ 1 r ≤ 0 → P₂ σ) :
    VT K low ω (vIte r B₁ B₂) P
      (fun σ σ' => (0 < σ 1 r ∧ Q₁ σ σ') ∨ (σ 1 r ≤ 0 ∧ Q₂ σ σ'))
      (fun σ => 5 * Pc K (wordLen (σ 1 r)) + (if 0 < σ 1 r then C₁ σ else C₂ σ)) := by
  have hs := spec_seq (spec_straight_pre (ldR 9 r) (nonJump_ldR 9 r)
      (fun c => CtxM K low c.mem ∧ P (Vm K c.mem)))
    (spec_ite (pre := fun c => CtxM K low c.mem ∧ P (Vm K c.mem) ∧ c.mem 9 = Vm K c.mem 1 r)
      (pre₁ := fun c => CtxM K low c.mem ∧ P₁ (Vm K c.mem))
      (pre₂ := fun c => CtxM K low c.mem ∧ P₂ (Vm K c.mem)) h₁ h₂
      (fun c _ ⟨a, b, e⟩ hpos => ⟨a, hp₁ _ b (e ▸ hpos)⟩)
      (fun c _ ⟨a, b, e⟩ hneg => ⟨a, hp₂ _ b (e ▸ hneg)⟩))
    (fun c c' _ _ _ ⟨e, hc, hp⟩ => by
      subst e
      obtain ⟨a, b, d, _⟩ := execs_test r hr c hc
      exact ⟨a, b ▸ hp, by rw [d, b]⟩)
  refine hs.conseq (fun c _ h => h) ?_
  rintro c c' _ _ ⟨hc, hp⟩ ⟨c1, _, ⟨rfl, -⟩, hite⟩
  obtain ⟨a, b, d, k⟩ := execs_test r hr c hc
  set c1 := execs (ldR 9 r) ω c
  have tc := testCost_le (K := K) c1
  rw [d] at tc
  have hpc : ∀ x : Config, ({ x with pc := 0 } : Config).mem = x.mem := fun _ => rfl
  simp only [hpc, b, d, Config.tick] at hite
  have hco1 : c1.coins = c.coins := execs_coins_plain (plain_ldR 9 r) ω c
  rcases hite with ⟨hpos, hc', hq, hk, ho⟩ | ⟨hneg, c2, _, ⟨hc2, hq, hk, ho⟩, rfl⟩
  · refine ⟨hc', Or.inl ⟨hpos, hq⟩, ?_, by rw [ho]; exact hco1⟩
    show _ ≤ _ + (_ + if 0 < Vm K c.mem 1 r then _ else _)
    rw [if_pos hpos]
    push_cast at hk
    have : (c1.cost : ℝ) ≤ c.cost + 3 * Pc K (wordLen (Vm K c.mem 1 r)) := by exact_mod_cast k
    have : (testCost 9 c1 : ℝ) ≤ Pc K (wordLen (Vm K c.mem 1 r)) := by exact_mod_cast tc
    have : (testCost 9 { c1 with pc := 0 } : ℝ) = testCost 9 c1 := rfl
    linarith
  · refine ⟨hc2, Or.inr ⟨hneg, hq⟩, ?_, by simp only [Config.tick]; rw [ho]; exact hco1⟩
    show _ ≤ _ + (_ + if 0 < Vm K c.mem 1 r then _ else _)
    rw [if_neg (not_lt.mpr hneg)]
    simp only [Config.tick] at hk ⊢
    push_cast at hk ⊢
    have : (c1.cost : ℝ) ≤ c.cost + 3 * Pc K (wordLen (Vm K c.mem 1 r)) := by exact_mod_cast k
    have : (testCost 9 c1 : ℝ) ≤ Pc K (wordLen (Vm K c.mem 1 r)) := by exact_mod_cast tc
    have : (testCost 9 { c1 with pc := 0 } : ℝ) = testCost 9 c1 := rfl
    have : (1 : ℝ) ≤ Pc K (wordLen (Vm K c.mem 1 r)) := by
      exact_mod_cast lin_le_Pc (K := K) _ 1 (by omega)
    linarith

/-- `while R r > 0 do B`. -/
def vWhile (r : ℕ) (B : Block) : Block :=
  (Block.straight (ldR 9 r)).seq (Block.while 9 (B.seq (Block.straight (ldR 9 r))))

/-- Overhead of one loop test. -/
def ovh (K r : ℕ) (σ : St) : ℝ := 4 * Pc K (wordLen (σ 1 r))

theorem VT_while {r : ℕ} (hr : r < 100) {B : Block} (I : St → St → Prop) (μ : St → St → ℕ)
    (Φ : St → St → ℝ) (CB : St → St → ℝ)
    (hB : ∀ σ₀, VT K low ω B (fun σ => I σ₀ σ ∧ 0 < σ 1 r)
      (fun σ σ' => I σ₀ σ' ∧ μ σ₀ σ' < μ σ₀ σ ∧
        CB σ₀ σ + ovh K r σ + ovh K r σ' + Φ σ₀ σ' ≤ Φ σ₀ σ) (CB σ₀))
    (hfin : ∀ σ₀ σ, I σ₀ σ → σ 1 r ≤ 0 → ovh K r σ ≤ Φ σ₀ σ) :
    VT K low ω (vWhile r B) (fun σ => I σ σ) (fun σ₀ σ => I σ₀ σ ∧ σ 1 r ≤ 0)
      (fun σ₀ => ovh K r σ₀ + Φ σ₀ σ₀) := by
  have hpc : ∀ x : Config, ({ x with pc := 0 } : Config).mem = x.mem := fun _ => rfl
  have hpcc : ∀ x : Config, ({ x with pc := 0 } : Config).cost = x.cost := fun _ => rfl
  let Inv : Config → Config → Prop := fun c₀ c =>
    CtxM K low c.mem ∧ c.mem 9 = Vm K c.mem 1 r ∧ I (Vm K c₀.mem) (Vm K c.mem) ∧
      (c.cost : ℝ) + Φ (Vm K c₀.mem) (Vm K c.mem) ≤ c₀.cost + Φ (Vm K c₀.mem) (Vm K c₀.mem) ∧
      c.coins = c₀.coins
  have hw := spec_while (ω := ω) (r := 9) (B := B.seq (Block.straight (ldR 9 r)))
    (fun c => CtxM K low c.mem ∧ c.mem 9 = Vm K c.mem 1 r ∧ I (Vm K c.mem) (Vm K c.mem))
    Inv (fun c₀ c => μ (Vm K c₀.mem) (Vm K c.mem))
    (fun c _ ⟨a, b, d⟩ => ⟨a, b, d, le_refl _, rfl⟩) ?body
  case body =>
    intro c₀ c _ ⟨hc, h9, hI, hcost, hco⟩ hpos
    have hs := spec_seq (hB (Vm K c₀.mem)) (spec_straight_pre (ldR 9 r) (nonJump_ldR 9 r)
      (fun c' => CtxM K low c'.mem)) (fun _ _ _ _ _ ⟨h, _⟩ => h)
    refine (hs.conseq (pre' := fun c₁ => c₁ = c.tick (testCost 9 c)) ?_ ?_)
    · rintro c₁ _ rfl
      exact ⟨hc, hI, h9 ▸ hpos⟩
    · rintro c₁ c₂ _ _ rfl ⟨c', _, ⟨hc', ⟨hI', hμ, hΦ⟩, hk, ho'⟩, he, _⟩
      have hcoins : (c₂.tick 1).coins = c₀.coins := by
        have h1 := execs_coins_plain (plain_ldR 9 r) ω c'
        have h2 : c₂.coins = (execs (ldR 9 r) ω c').coins := by rw [he]
        have h3 : (c₂.tick 1).coins = c₂.coins := rfl
        have h4 : (c.tick (testCost 9 c)).coins = c.coins := rfl
        rw [h3, h2, h1, ho', h4, hco]
      obtain ⟨a, b, d, k⟩ := execs_test r hr c' hc'
      have tc := testCost_le (K := K) c
      rw [h9] at tc
      have hm2 : c₂.mem = (execs (ldR 9 r) ω c').mem := by rw [he]
      have hk2 : c₂.cost = (execs (ldR 9 r) ω c').cost := by rw [he]
      have ht1 : (c₂.tick 1).mem = c₂.mem := rfl
      have ht2 : (c₂.tick 1).cost = c₂.cost + 1 := rfl
      have hct : (c.tick (testCost 9 c)).mem = c.mem := rfl
      have hct2 : (c.tick (testCost 9 c)).cost = c.cost + testCost 9 c := rfl
      rw [hct] at hμ hΦ hk
      rw [hct2] at hk
      refine ⟨⟨by rw [ht1, hm2]; exact a, by rw [ht1, hm2, d, b], by rw [ht1, hm2, b]; exact hI',
        ?_, hcoins⟩, by show μ _ (Vm K (c₂.tick 1).mem) < _; rw [ht1, hm2, b]; exact hμ⟩
      rw [ht1, hm2, b, ht2, hk2]
      simp only [ovh] at hΦ
      push_cast at hk ⊢
      have : ((execs (ldR 9 r) ω c').cost : ℝ) ≤
          c'.cost + 3 * Pc K (wordLen (Vm K c'.mem 1 r)) := by exact_mod_cast k
      have : (testCost 9 c : ℝ) ≤ Pc K (wordLen (Vm K c.mem 1 r)) := by exact_mod_cast tc
      have : (1 : ℝ) ≤ Pc K (wordLen (Vm K c.mem 1 r)) := by
        exact_mod_cast lin_le_Pc (K := K) _ 1 (by omega)
      linarith
  have hs := spec_seq (spec_straight_pre (ldR 9 r) (nonJump_ldR 9 r)
      (fun c => CtxM K low c.mem ∧ I (Vm K c.mem) (Vm K c.mem))) hw
    (fun c c' _ _ _ ⟨e, hc, hI⟩ => by
      subst e
      obtain ⟨a, b, d, _⟩ := execs_test r hr c hc
      exact ⟨a, by rw [hpc, d, b], by rw [hpc, b]; exact hI⟩)
  refine hs.conseq (fun c _ h => h) ?_
  rintro c c' _ _ ⟨hc, hI⟩ ⟨c1, _, ⟨he, -⟩, cf, _, ⟨hcf, h9, hIf, hcost, hcof⟩, hneg, rfl⟩
  have hcoins : (((cf.tick (testCost 9 cf)).tick 1 : Config)).coins = c.coins := by
    have h1 := execs_coins_plain (plain_ldR 9 r) ω c
    have h2 : c1.coins = (execs (ldR 9 r) ω c).coins := by rw [he]
    show cf.coins = c.coins
    rw [hcof, h2, h1]
  obtain ⟨a, b, d, k⟩ := execs_test r hr c hc
  have hm1 : c1.mem = (execs (ldR 9 r) ω c).mem := by rw [he]
  have hk1 : c1.cost = (execs (ldR 9 r) ω c).cost := by rw [he]
  rw [hm1, b, hk1] at hcost
  rw [hm1, b] at hIf
  refine ⟨hcf, ⟨hIf, h9 ▸ hneg⟩, ?_, hcoins⟩
  have hf := hfin _ _ hIf (h9 ▸ hneg)
  have tc := testCost_le (K := K) cf
  rw [h9] at tc
  simp only [Config.tick, ovh] at hf ⊢
  push_cast
  have : ((execs (ldR 9 r) ω c).cost : ℝ) ≤
      c.cost + 3 * Pc K (wordLen (Vm K c.mem 1 r)) := by exact_mod_cast k
  have : (testCost 9 cf : ℝ) ≤ Pc K (wordLen (Vm K cf.mem 1 r)) := by exact_mod_cast tc
  have : (1 : ℝ) ≤ Pc K (wordLen (Vm K c.mem 1 r)) := by
    exact_mod_cast lin_le_Pc (K := K) _ 1 (by omega)
  linarith

/-- The simulation registers: `rK = 0` (holds `K`), `rJ = 6`, scratch `1 … 5`. -/
def simR : SimRegs := ⟨0, 6, 1⟩

theorem simR_OK (hK : 10 ≤ K) : simR.OK K := by
  unfold SimRegs.OK simR; simp only; omega

/-- Call the black box `Q` on the frame whose tag is in register `rg`. -/
def vCall (Q : Program) (rg : ℕ) : Block :=
  (Block.straight (ldR 6 rg)).seq (simBlock simR Q)

theorem costWithin_nonneg {Q : Program} {inp : List ℤ} {T : ℝ}
    (hc : CostWithin Q blankTape inp T) : 0 ≤ T := by
  obtain ⟨t, _, h⟩ := hc
  exact le_trans (by positivity) h

theorem VT_call {Q : Program} (hQ : Deterministic Q) {inp out : List ℤ} {T : ℝ}
    (ho : Outputs Q blankTape inp out) (hct : CostWithin Q blankTape inp T) {rg : ℕ}
    (hrg : rg < 100) :
    VT K low ω (vCall Q rg)
      (fun σ => 2 ≤ σ 1 rg ∧ σ 1 rg < K ∧ ∀ i, σ (σ 1 rg).toNat i = initMem inp i)
      (fun σ σ' => ∃ qm : ℕ → ℤ, σ' = Function.update σ (σ 1 rg).toNat qm ∧
        outputOf ⟨0, qm, 0, 0⟩ = out)
      (fun σ => 3 * Pc K (wordLen (σ 1 rg)) + 200 * (2 * wordLen (K : ℤ) + 20) * T) := by
  have hT := costWithin_nonneg hct
  intro P b hP c hpc ⟨hc, h2, hlt, hinit⟩
  have hK := hc.2.1
  have hR := simR_OK (K := K) (by omega)
  obtain ⟨c1, hc1pc, hr1, ⟨he, -⟩⟩ := spec_straight_pre (ldR 6 rg) (nonJump_ldR 6 rg)
    (fun _ => True) P b hP.seq_left c hpc trivial
  obtain ⟨m1, _, k1⟩ := execs_ldR ω 6 rg hrg (by norm_num) (by norm_num) (by norm_num) c
    hc.1 (by omega)
  rw [Vm_frame c.mem rg (show 1 < K by omega)] at m1 k1
  have hm1 : c1.mem = (execs (ldR 6 rg) ω c).mem := by rw [he]
  have hk1 : c1.cost = (execs (ldR 6 rg) ω c).cost := by rw [he]
  set J := Vm K c.mem 1 rg
  set j := J.toNat
  have hjK : j < K := by omega
  have hJ : (j : ℤ) = J := Int.toNat_of_nonneg (by omega)
  have hc1 : CtxM K low c1.mem := by rw [hm1]; exact CtxM_ldR _ _ hc (by norm_num) (by norm_num) m1
  have hV1 : Vm K c1.mem = Vm K c.mem := by
    rw [hm1, m1, Vm_update_low _ _ (by omega), Vm_update_low _ _ (by omega),
      Vm_update_low _ _ (by omega)]
  have hpre : c1.mem simR.rK = (K : ℤ) ∧ c1.mem simR.rJ = (j : ℤ) ∧
      ∀ n, c1.mem (frameAddr K j n) = initMem inp n := by
    refine ⟨hc1.1, ?_, fun n => ?_⟩
    · show c1.mem 6 = _; rw [hm1, m1, hJ]; simp
    · rw [Vm_frame c1.mem n hjK, hV1]; exact hinit n
  obtain ⟨c2, hc2pc, hr2, hco, ⟨qm, hag, hout⟩, hk2⟩ :=
    spec_callQ (j := j) hR ω hQ ho hct P (b + (Block.straight (ldR 6 rg)).len)
      hP.seq_right c1 hc1pc hpre
  refine ⟨c2, hc2pc, ?_, ?_⟩
  · refine hr1.trans ?_
    simpa [vCall, Block.seq, add_assoc] using hr2
  have hcoin1 : c1.coins = c.coins := by
    rw [show c1.coins = (execs (ldR 6 rg) ω c).coins by rw [he]]
    exact execs_coins_plain (plain_ldR 6 rg) ω c
  have hagf := hag.1
  have hago := hag.2
  have hlow : ∀ a, (a = 0 ∨ 10 ≤ a) → a < K → c2.mem a = c1.mem a := by
    intro a ha haK
    exact hago a (by unfold SimRegs.NotScr simR; simp only; omega)
      (fun n e => by have := le_frameAddr K j n; omega)
  have hframe : ∀ t i, t < K → t ≠ j → c2.mem (frameAddr K t i) = c1.mem (frameAddr K t i) := by
    intro t i ht htj
    have := le_frameAddr K t i
    exact hago _ (by unfold SimRegs.NotScr simR; simp only; omega)
      (fun n e => htj ((frameAddr_eq_iff ht hjK).1 e).1)
  refine ⟨⟨by rw [hlow 0 (Or.inl rfl) (by omega)]; exact hc1.1, hK, fun a ha haK => by
    rw [hlow a (Or.inr ha) haK]; exact hc1.2.2 a ha haK⟩, ⟨qm, ?_, hout⟩, ?_, hco.trans hcoin1⟩
  · funext t i
    by_cases htj : t = j
    · subst htj
      rw [Function.update_self]; unfold Vm; rw [if_pos hjK]; exact hagf i
    · rw [Function.update_of_ne htj, ← hV1]
      unfold Vm
      by_cases ht : t < K
      · rw [if_pos ht, if_pos ht]; exact hframe t i ht htj
      · rw [if_neg ht, if_neg ht]
  · have hW : (simR.W K j : ℝ) ≤ 2 * wordLen (K : ℤ) + 20 := by
      have := wordLen_mono (u := (j : ℤ)) (v := (K : ℤ)) (by simp; omega)
      have a6 := adrLen_le_self 6
      have a0 := adrLen_le_self 0
      unfold SimRegs.W simR; simp only
      push_cast
      have : (wordLen (j : ℤ) : ℝ) ≤ wordLen (K : ℤ) := by exact_mod_cast this
      have : (adrLen (1 + 5) : ℝ) ≤ 7 := by exact_mod_cast (adrLen_le_self 6)
      have : (adrLen 0 : ℝ) ≤ 1 := by exact_mod_cast a0
      have : (adrLen 6 : ℝ) ≤ 7 := by exact_mod_cast a6
      linarith
    have : (c1.cost : ℝ) ≤ c.cost + 3 * Pc K (wordLen J) := by rw [hk1]; exact_mod_cast k1
    have : 200 * (simR.W K j : ℝ) * T ≤ 200 * (2 * wordLen (K : ℤ) + 20) * T := by
      gcongr
    linarith

/-! ### Derived rules -/

theorem VT_exists {α : Type} {B : Block} {P : α → St → Prop} {Q : St → St → Prop} {C : St → ℝ}
    (h : ∀ a, VT K low ω B (P a) Q C) : VT K low ω B (fun σ => ∃ a, P a σ) Q C := by
  intro Pr b hP c hpc ⟨hc, a, ha⟩
  exact h a Pr b hP c hpc ⟨hc, ha⟩

theorem VT_pre {B : Block} {P : St → Prop} {Q : St → St → Prop} {C : St → ℝ}
    (h : VT K low ω B P Q C) : VT K low ω B P (fun σ σ' => P σ ∧ Q σ σ') C := by
  intro Pr b hP c hpc ⟨hc, hp⟩
  obtain ⟨c', h1, h2, h3, h4, h5⟩ := h Pr b hP c hpc ⟨hc, hp⟩
  exact ⟨c', h1, h2, h3, ⟨hp, h4⟩, h5⟩

theorem VT.strengthen {B : Block} {P : St → Prop} {Q : St → St → Prop} {C : St → ℝ}
    (h : VT K low ω B P Q C) (P' : St → Prop) (hP : ∀ σ, P' σ → P σ) :
    VT K low ω B P' (fun σ σ' => P' σ ∧ Q σ σ') C :=
  VT_pre (h.conseq hP (fun _ _ _ h => h) (fun _ _ => le_rfl))

theorem VT_skip : VT K low ω Block.skip (fun _ => True) (fun σ σ' => σ' = σ) (fun _ => 0) := by
  intro Pr b hP c hpc ⟨hc, _⟩
  obtain ⟨c', h1, h2, h3⟩ := spec_skip ω Pr b hP c hpc trivial
  subst h3
  exact ⟨_, h1, h2, hc, rfl, by simp⟩

/-- Counted loop: `while R rr > 0 do (B; R rt += R r1; R rr -= R r1)`. -/
def vFor (rt rr r1 : ℕ) (B : Block) : Block :=
  vWhile rr (B.seq ((Block.straight (pAdd rt rt r1)).seq (Block.straight (pSub rr rr r1))))

def oFor (K Wt : ℕ) : ℝ := 30 * Pc K (2 * Wt + 2)

theorem wordLen_le_of_abs_le {u v : ℤ} (h : |u| ≤ |v|) : wordLen u ≤ wordLen v :=
  wordLen_mono (by
    have := Int.natAbs_le_iff_sq_le.mpr (show u ^ 2 ≤ v ^ 2 from by nlinarith [abs_nonneg u, sq_abs u, sq_abs v]); omega)

theorem VT_for {rt rr r1 : ℕ} (hrt : rt < 100) (hrr : rr < 100) (hr1 : r1 < 100)
    (h12 : rt ≠ rr) (h13 : rt ≠ r1) (h23 : rr ≠ r1) {B : Block} (n Wt : ℕ)
    (I : St → ℕ → St → Prop) (cB : ℝ) (hcB : 0 ≤ cB)
    (hI : ∀ σ₀ k σ v w, I σ₀ k σ → I σ₀ k (vupd (vupd σ 1 rt v) 1 rr w))
    (hB : ∀ σ₀ k, k < n → VT K low ω B
      (fun σ => I σ₀ k σ ∧ σ 1 rr = ((n - k : ℕ) : ℤ) ∧ σ 1 rt = σ₀ 1 rt + k ∧ σ 1 r1 = 1)
      (fun σ σ' => I σ₀ (k + 1) σ' ∧ σ' 1 rr = σ 1 rr ∧ σ' 1 rt = σ 1 rt ∧ σ' 1 r1 = 1)
      (fun _ => cB)) :
    VT K low ω (vFor rt rr r1 B)
      (fun σ => I σ 0 σ ∧ σ 1 rr = n ∧ σ 1 r1 = 1 ∧ 0 ≤ σ 1 rt ∧
        wordLen (σ 1 rt + n) ≤ Wt ∧ wordLen (n : ℤ) ≤ Wt)
      (fun σ₀ σ => I σ₀ n σ ∧ σ 1 rr = 0 ∧ σ 1 rt = σ₀ 1 rt + n ∧ σ 1 r1 = 1)
      (fun _ => n * (cB + oFor K Wt) + 2 * oFor K Wt) := by
  have hPc : ∀ X, X ≤ 2 * Wt + 2 → (Pc K X : ℝ) ≤ Pc K (2 * Wt + 2) := fun X hX =>
    Nat.cast_le.mpr (Pc_mono hX)
  let I' : St → St → Prop := fun σ₀ σ => ∃ k ≤ n, I σ₀ k σ ∧ σ 1 rr = ((n - k : ℕ) : ℤ) ∧
    σ 1 rt = σ₀ 1 rt + k ∧ σ 1 r1 = 1 ∧ 0 ≤ σ₀ 1 rt ∧ wordLen (σ₀ 1 rt + n) ≤ Wt ∧
      wordLen (n : ℤ) ≤ Wt
  let Φ : St → St → ℝ := fun _ σ => (σ 1 rr).toNat * (cB + oFor K Wt) + oFor K Wt
  have hw2 : wordLen (1 : ℤ) = 2 := wordLen_one
  -- the increment step
  have hinc : VT K low ω ((Block.straight (pAdd rt rt r1)).seq (Block.straight (pSub rr rr r1)))
      (fun σ => wordLen (σ 1 rt) ≤ Wt ∧ wordLen (σ 1 rr) ≤ Wt ∧ σ 1 r1 = 1)
      (fun σ σ'' => σ'' = vupd (vupd σ 1 rt (σ 1 rt + 1)) 1 rr (σ 1 rr - 1))
      (fun _ => 20 * Pc K (2 * Wt + 2)) := by
    have h := VT_seq ((VT_pAdd (K := K) (low := low) (ω := ω) rt rt r1 hrt hrt hr1).strengthen
        (fun σ => wordLen (σ 1 rt) ≤ Wt ∧ wordLen (σ 1 rr) ≤ Wt ∧ σ 1 r1 = 1) (fun _ _ => trivial))
      (VT_pSub (K := K) (low := low) (ω := ω) rr rr r1 hrr hrr hr1)
      (fun _ _ _ _ => trivial) (fun _ => 20 * Pc K (2 * Wt + 2)) ?_
    · refine h.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
      rintro σ σ'' ⟨h1, h2, h3⟩ ⟨σ', ⟨_, rfl⟩, rfl⟩
      simp only [vupd_apply, h3, and_self, if_true, if_false, true_and, h12, Ne.symm h12, h23,
        Ne.symm h23, and_false, h13, Ne.symm h13]
    · rintro σ σ' ⟨h1, h2, h3⟩ ⟨_, rfl⟩
      simp only [vupd_apply, h3, and_self, if_true, if_false, true_and, h12, Ne.symm h12, h23,
        Ne.symm h23, and_false, h13, Ne.symm h13]
      rw [hw2]
      have := hPc (wordLen (σ 1 rt) + 2) (by omega)
      have := hPc (wordLen (σ 1 rr) + 2) (by omega)
      push_cast
      linarith
  have hks : ∀ σ₀ k, k < n → VT K low ω (B.seq ((Block.straight (pAdd rt rt r1)).seq
      (Block.straight (pSub rr rr r1))))
      (fun σ => k < n ∧ I σ₀ k σ ∧
        σ 1 rr = ((n - k : ℕ) : ℤ) ∧ σ 1 rt = σ₀ 1 rt + k ∧ σ 1 r1 = 1 ∧ 0 ≤ σ₀ 1 rt ∧
        wordLen (σ₀ 1 rt + n) ≤ Wt ∧ wordLen (n : ℤ) ≤ Wt)
      (fun σ σ' => I' σ₀ σ' ∧ (σ' 1 rr).toNat < (σ 1 rr).toNat ∧
        (cB + 20 * Pc K (2 * Wt + 2)) + ovh K rr σ + ovh K rr σ' + Φ σ₀ σ' ≤ Φ σ₀ σ)
      (fun _ => cB + 20 * Pc K (2 * Wt + 2)) := by
    intro σ₀ k hk
    have hs := VT_seq ((hB σ₀ k hk).strengthen (fun σ => k < n ∧ I σ₀ k σ ∧
        σ 1 rr = ((n - k : ℕ) : ℤ) ∧ σ 1 rt = σ₀ 1 rt + k ∧ σ 1 r1 = 1 ∧ 0 ≤ σ₀ 1 rt ∧
        wordLen (σ₀ 1 rt + n) ≤ Wt ∧ wordLen (n : ℤ) ≤ Wt)
        (fun σ ⟨_, a, b, c, d, _⟩ => ⟨a, b, c, d⟩)) hinc ?_
      (fun _ => cB + 20 * Pc K (2 * Wt + 2)) (fun _ _ _ _ => le_rfl)
    · refine (VT.conseq hs (fun σ h => h) ?_ (fun _ _ => le_rfl))
      rintro σ σ'' _ ⟨σ', ⟨⟨hk', hIk, hrr', hrt', hr1', h0, hW, hWn⟩, hI', e1, e2, e3⟩, rfl⟩
      refine ⟨⟨k + 1, by omega, hI _ _ _ _ _ hI', ?_, ?_, ?_, h0, hW, hWn⟩, ?_, ?_⟩
      · simp only [vupd_apply, and_self, if_true, e1, hrr']; push_cast; omega
      · simp only [vupd_apply, and_self, if_true, h12, and_false, if_false, e2, hrt']
        push_cast; ring
      · simp only [vupd_apply, h23, Ne.symm h23, h13, Ne.symm h13, and_false, if_false, e3]
        try exact hr1'
      · simp only [vupd_apply, and_self, if_true, e1, hrr']; try omega
      · simp only [Φ, ovh, vupd_apply, and_self, if_true, e1, hrr']
        have e4 : (((n - k : ℕ) : ℤ) - 1).toNat = n - k - 1 := by omega
        have e5 : (((n - k : ℕ) : ℤ)).toNat = n - k := by omega
        rw [e4, e5]
        have hnk : ((n - k : ℕ) : ℝ) = ((n - k - 1 : ℕ) : ℝ) + 1 := by
          rw [show n - k = (n - k - 1) + 1 by omega]; push_cast; ring
        rw [hnk]
        have w1 : wordLen (((n - k : ℕ) : ℤ)) ≤ Wt :=
          le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; try omega)) hWn
        have w2 : wordLen (((n - k : ℕ) : ℤ) - 1) ≤ Wt :=
          le_trans (wordLen_mono (by omega)) hWn
        have := hPc _ (show wordLen (((n - k : ℕ) : ℤ)) ≤ 2 * Wt + 2 by omega)
        have := hPc _ (show wordLen (((n - k : ℕ) : ℤ) - 1) ≤ 2 * Wt + 2 by omega)
        simp only [oFor]
        nlinarith
    · rintro σ σ' ⟨hk', hIk, hrr', hrt', hr1', h0, hW, hWn⟩ ⟨_, _, e1, e2, e3⟩
      refine ⟨?_, ?_, e3⟩
      · rw [e2, hrt']
        exact le_trans (wordLen_mono (by omega)) hW
      · rw [e1, hrr']
        exact le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; try omega)) hWn
  have hbody : ∀ σ₀, VT K low ω (B.seq ((Block.straight (pAdd rt rt r1)).seq
      (Block.straight (pSub rr rr r1))))
      (fun σ => I' σ₀ σ ∧ 0 < σ 1 rr)
      (fun σ σ' => I' σ₀ σ' ∧ (σ' 1 rr).toNat < (σ 1 rr).toNat ∧
        (cB + 20 * Pc K (2 * Wt + 2)) + ovh K rr σ + ovh K rr σ' + Φ σ₀ σ' ≤ Φ σ₀ σ)
      (fun _ => cB + 20 * Pc K (2 * Wt + 2)) := by
    intro σ₀
    have hks' : ∀ k, VT K low ω (B.seq ((Block.straight (pAdd rt rt r1)).seq
        (Block.straight (pSub rr rr r1))))
        (fun σ => k < n ∧ I σ₀ k σ ∧
          σ 1 rr = ((n - k : ℕ) : ℤ) ∧ σ 1 rt = σ₀ 1 rt + k ∧ σ 1 r1 = 1 ∧ 0 ≤ σ₀ 1 rt ∧
          wordLen (σ₀ 1 rt + n) ≤ Wt ∧ wordLen (n : ℤ) ≤ Wt)
        (fun σ σ' => I' σ₀ σ' ∧ (σ' 1 rr).toNat < (σ 1 rr).toNat ∧
          (cB + 20 * Pc K (2 * Wt + 2)) + ovh K rr σ + ovh K rr σ' + Φ σ₀ σ' ≤ Φ σ₀ σ)
        (fun _ => cB + 20 * Pc K (2 * Wt + 2)) := by
      intro k
      by_cases hk : k < n
      · exact hks σ₀ k hk
      · intro Pr b hP c hpc ⟨_, hk', _⟩; exact absurd hk' hk
    refine VT.conseq (VT_exists hks') ?_ (fun _ _ _ h => h) (fun _ _ => le_rfl)
    rintro σ ⟨⟨k, hk, hI, hrr', hrt', hr1', h0, hW, hWn⟩, hpos⟩
    exact ⟨k, by omega, hI, hrr', hrt', hr1', h0, hW, hWn⟩
  have hw := VT_while (K := K) (low := low) (ω := ω) hrr I' (fun _ σ => (σ 1 rr).toNat) Φ
    (fun _ _ => cB + 20 * Pc K (2 * Wt + 2)) hbody ?_
  · refine hw.conseq ?_ ?_ ?_
    · rintro σ ⟨hI0, hn, h1, h0, hW, hWn⟩
      exact ⟨0, by omega, hI0, by simpa using hn, by simp, h1, h0, hW, hWn⟩
    · rintro σ₀ σ _ ⟨⟨k, hk, hIk, hrr', hrt', hr1', _⟩, hneg⟩
      have : k = n := by omega
      subst this
      exact ⟨hIk, by rw [hrr']; simp, hrt', hr1'⟩
    · rintro σ ⟨hI0, hn, h1, h0, hW, hWn⟩
      simp only [Φ, ovh, hn, Int.toNat_natCast]
      have := hPc _ (show wordLen ((n : ℕ) : ℤ) ≤ 2 * Wt + 2 by omega)
      simp only [oFor]
      nlinarith
  · rintro σ₀ σ ⟨k, hk, hIk, hrr', _⟩ hneg
    simp only [Φ, ovh]
    have : σ 1 rr = 0 := by omega
    rw [this]
    have := hPc 1 (by omega)
    simp only [oFor, Int.toNat_zero, wordLen_zero, Nat.cast_zero, zero_mul, zero_add]
    have : (0 : ℝ) ≤ Pc K (2 * Wt + 2) := by positivity
    linarith

/-! ### Determinism -/

theorem noRand_ldR (p r : ℕ) : (Block.straight (ldR p r)).NoRand :=
  Block.noRand_straight (by simp [ldR, regAddr])

theorem noRand_vIte {r : ℕ} {B₁ B₂ : Block} (h₁ : B₁.NoRand) (h₂ : B₂.NoRand) :
    (vIte r B₁ B₂).NoRand := (noRand_ldR 9 r).seq (h₁.ite h₂)

theorem noRand_vWhile {r : ℕ} {B : Block} (h : B.NoRand) : (vWhile r B).NoRand :=
  (noRand_ldR 9 r).seq ((h.seq (noRand_ldR 9 r)).while)

theorem noRand_vCall (Q : Program) (rg : ℕ) : (vCall Q rg).NoRand :=
  (noRand_ldR 6 rg).seq (simBlock_noRand _ _)

theorem noRand_pSet (r : ℕ) (v : ℤ) : (Block.straight (pSet r v)).NoRand :=
  Block.noRand_straight (by simp [pSet, stR, regAddr])

theorem noRand_pBin (mk : ℕ → ℕ → ℕ → Instr) (h : ∀ d, mk 2 2 3 ≠ Instr.rand d) (r a b : ℕ) :
    (Block.straight (pBin mk r a b)).NoRand :=
  Block.noRand_straight (by intro d; simp [pBin, ldR, stR, regAddr]; exact fun e => h d e.symm)

theorem noRand_pAdd (r a b : ℕ) : (Block.straight (pAdd r a b)).NoRand :=
  noRand_pBin _ (fun _ => by simp) r a b
theorem noRand_pSub (r a b : ℕ) : (Block.straight (pSub r a b)).NoRand :=
  noRand_pBin _ (fun _ => by simp) r a b
theorem noRand_pMul (r a b : ℕ) : (Block.straight (pMul r a b)).NoRand :=
  noRand_pBin _ (fun _ => by simp) r a b
theorem noRand_pDiv (r a b : ℕ) : (Block.straight (pDiv r a b)).NoRand :=
  noRand_pBin _ (fun _ => by simp) r a b
theorem noRand_pMod (r a b : ℕ) : (Block.straight (pMod r a b)).NoRand :=
  noRand_pBin _ (fun _ => by simp) r a b

theorem noRand_pRd (r x y : ℕ) : (Block.straight (pRd r x y)).NoRand :=
  Block.noRand_straight (by simp [pRd, ldR, stR, regAddr, dynAddr])
theorem noRand_pWr (x y s : ℕ) : (Block.straight (pWr x y s)).NoRand :=
  Block.noRand_straight (by simp [pWr, ldR, regAddr, dynAddr])
theorem noRand_pPhys (r x : ℕ) : (Block.straight (pPhys r x)).NoRand :=
  Block.noRand_straight (by simp [pPhys, ldR, stR, regAddr])

theorem noRand_vFor {rt rr r1 : ℕ} {B : Block} (h : B.NoRand) : (vFor rt rr r1 B).NoRand :=
  noRand_vWhile (h.seq ((noRand_pAdd _ _ _).seq (noRand_pSub _ _ _)))

/-! ### Functional sequencing and uniform costs -/

theorem VT_seqF {B₁ B₂ : Block} {P₁ P₂ : St → Prop} {F₁ F₂ : St → St} {C₁ C₂ : St → ℝ}
    (h₁ : VT K low ω B₁ P₁ (fun σ σ' => σ' = F₁ σ) C₁)
    (h₂ : VT K low ω B₂ P₂ (fun σ σ' => σ' = F₂ σ) C₂)
    (hmid : ∀ σ, P₁ σ → P₂ (F₁ σ)) :
    VT K low ω (B₁.seq B₂) P₁ (fun σ σ' => σ' = F₂ (F₁ σ)) (fun σ => C₁ σ + C₂ (F₁ σ)) :=
  (VT_seq h₁ h₂ (fun σ σ' h e => e ▸ hmid σ h) _ (fun σ σ' _ e => by rw [e])).conseq
    (fun _ h => h) (fun σ σ'' _ ⟨σ', e1, e2⟩ => by rw [e2, e1]) (fun _ _ => le_rfl)

/-- Uniform cost unit for values of bit length at most `Wb`. -/
def U (K Wb : ℕ) : ℝ := 14 * Pc K (3 * Wb)

theorem Pc_le_U {X Wb : ℕ} (h : X ≤ 3 * Wb) (k : ℕ) (hk : k ≤ 14) :
    (k * Pc K X : ℝ) ≤ U K Wb := by
  unfold U
  have h1 : ((Pc K X : ℕ) : ℝ) ≤ ((Pc K (3 * Wb) : ℕ) : ℝ) := Nat.cast_le.mpr (Pc_mono h)
  have h2 : (0 : ℝ) ≤ ((Pc K X : ℕ) : ℝ) := Nat.cast_nonneg _
  have h3 : ((k : ℕ) : ℝ) ≤ 14 := by exact_mod_cast hk
  have h4 : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((k : ℕ) : ℝ) * ((Pc K X : ℕ) : ℝ) ≤ 14 * ((Pc K X : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right h3 h2
    _ ≤ 14 * ((Pc K (3 * Wb) : ℕ) : ℝ) := by linarith

theorem U_nonneg (Wb : ℕ) : 0 ≤ U K Wb := by unfold U; have := Nat.cast_nonneg (α := ℝ) (Pc K (3 * Wb)); linarith

variable (Wb : ℕ)

theorem VT_set (r : ℕ) (v : ℤ) (hr : r < 100) (hv : wordLen v ≤ Wb) :
    VT K low ω (Block.straight (pSet r v)) (fun _ => True) (fun σ σ' => σ' = vupd σ 1 r v)
      (fun _ => U K Wb) :=
  (VT_pSet r v hr).conseq (fun _ h => h) (fun _ _ _ h => h)
    (fun _ _ => by exact_mod_cast Pc_le_U (K := K) (by omega) 4 (by norm_num))

theorem VT_add (r a b : ℕ) (hr : r < 100) (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pAdd r a b)) (fun σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb)
      (fun σ σ' => σ' = vupd σ 1 r (σ 1 a + σ 1 b)) (fun _ => U K Wb) :=
  (VT_pAdd r a b hr ha hb).conseq (fun _ _ => trivial) (fun _ _ _ h => h)
    (fun _ ⟨h1, h2⟩ => by exact_mod_cast Pc_le_U (K := K) (by omega) 10 (by norm_num))

theorem VT_sub (r a b : ℕ) (hr : r < 100) (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pSub r a b)) (fun σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb)
      (fun σ σ' => σ' = vupd σ 1 r (σ 1 a - σ 1 b)) (fun _ => U K Wb) :=
  (VT_pSub r a b hr ha hb).conseq (fun _ _ => trivial) (fun _ _ _ h => h)
    (fun _ ⟨h1, h2⟩ => by exact_mod_cast Pc_le_U (K := K) (by omega) 10 (by norm_num))

theorem VT_mul (r a b : ℕ) (hr : r < 100) (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pMul r a b)) (fun σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb)
      (fun σ σ' => σ' = vupd σ 1 r (σ 1 a * σ 1 b)) (fun _ => U K Wb) :=
  (VT_pMul r a b hr ha hb).conseq (fun _ _ => trivial) (fun _ _ _ h => h)
    (fun _ ⟨h1, h2⟩ => by exact_mod_cast Pc_le_U (K := K) (by omega) 10 (by norm_num))

theorem VT_div (r a b : ℕ) (hr : r < 100) (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pDiv r a b)) (fun σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb)
      (fun σ σ' => σ' = vupd σ 1 r (σ 1 a / σ 1 b)) (fun _ => U K Wb) :=
  (VT_pDiv r a b hr ha hb).conseq (fun _ _ => trivial) (fun _ _ _ h => h)
    (fun _ ⟨h1, h2⟩ => by exact_mod_cast Pc_le_U (K := K) (by omega) 10 (by norm_num))

theorem VT_mod (r a b : ℕ) (hr : r < 100) (ha : a < 100) (hb : b < 100) :
    VT K low ω (Block.straight (pMod r a b)) (fun σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb)
      (fun σ σ' => σ' = vupd σ 1 r (σ 1 a % σ 1 b)) (fun _ => U K Wb) :=
  (VT_pMod r a b hr ha hb).conseq (fun _ _ => trivial) (fun _ _ _ h => h)
    (fun _ ⟨h1, h2⟩ => by exact_mod_cast Pc_le_U (K := K) (by omega) 10 (by norm_num))

theorem VT_rd (r x y : ℕ) (hr : r < 100) (hx : x < 100) (hy : y < 100) :
    VT K low ω (Block.straight (pRd r x y))
      (fun σ => 0 ≤ σ 1 x ∧ σ 1 x < K ∧ 0 ≤ σ 1 y ∧ wordLen (σ 1 x) ≤ Wb ∧ wordLen (σ 1 y) ≤ Wb ∧
        wordLen (σ (σ 1 x).toNat (σ 1 y).toNat) ≤ Wb)
      (fun σ σ' => σ' = vupd σ 1 r (σ (σ 1 x).toNat (σ 1 y).toNat)) (fun _ => U K Wb) :=
  (VT_pRd r x y hr hx hy).conseq (fun _ ⟨a, b, c, _⟩ => ⟨a, b, c⟩) (fun _ _ _ h => h)
    (fun _ ⟨_, _, _, h1, h2, h3⟩ => by exact_mod_cast Pc_le_U (K := K) (by omega) 14 (by norm_num))

theorem VT_wr (x y s : ℕ) (hx : x < 100) (hy : y < 100) (hs : s < 100) :
    VT K low ω (Block.straight (pWr x y s))
      (fun σ => 0 ≤ σ 1 x ∧ σ 1 x < K ∧ 0 ≤ σ 1 y ∧ wordLen (σ 1 x) ≤ Wb ∧ wordLen (σ 1 y) ≤ Wb ∧
        wordLen (σ 1 s) ≤ Wb)
      (fun σ σ' => σ' = vupd σ (σ 1 x).toNat (σ 1 y).toNat (σ 1 s)) (fun _ => U K Wb) :=
  (VT_pWr x y s hx hy hs).conseq (fun _ ⟨a, b, c, _⟩ => ⟨a, b, c⟩) (fun _ _ _ h => h)
    (fun _ ⟨_, _, _, h1, h2, h3⟩ => by exact_mod_cast Pc_le_U (K := K) (by omega) 14 (by norm_num))

end VT

/-! ## Agreement outside a set of registers -/

def Agr (σ₀ σ : St) (E : List ℕ) : Prop := ∀ t i, (t = 1 → i ∉ E) → σ t i = σ₀ t i

theorem Agr.refl (σ : St) (E : List ℕ) : Agr σ σ E := fun _ _ _ => rfl

theorem Agr.upd {σ₀ σ : St} {E : List ℕ} (h : Agr σ₀ σ E) {r : ℕ} (hr : r ∈ E) (v : ℤ) :
    Agr σ₀ (vupd σ 1 r v) E := by
  intro t i hti
  rw [vupd_apply]
  split_ifs with h'
  · obtain ⟨rfl, rfl⟩ := h'; exact absurd hr (hti rfl)
  · exact h t i hti

theorem Agr.trans {σ₀ σ σ' : St} {E : List ℕ} (h : Agr σ₀ σ E) (h' : Agr σ σ' E) :
    Agr σ₀ σ' E := fun t i hti => (h' t i hti).trans (h t i hti)

theorem Agr.reg {σ₀ σ : St} {E : List ℕ} (h : Agr σ₀ σ E) {r : ℕ} (hr : r ∉ E) :
    σ 1 r = σ₀ 1 r := h 1 r (fun _ => hr)

theorem Agr.frame {σ₀ σ : St} {E : List ℕ} (h : Agr σ₀ σ E) {t : ℕ} (ht : t ≠ 1) (i : ℕ) :
    σ t i = σ₀ t i := h t i (fun e => absurd e ht)

end TOP
end SubsetSumPartialMatch.SubsetSum


