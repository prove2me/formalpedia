-- Prove2me | Definitions.hex_be.hex_5e.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_A
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:22:13.907768+00:00
-- url     : https://prove2.me/theorems/be5ec182-5162-42b7-8167-dd4c0d2b75cb
-- title:
--   ENUM library A: register-machine micro-operations with verified costs on the log-cost RAM
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13). It models a bank of registers and memory frames on the logarithmic-cost RAM (frame $t$ occupies the addresses $(i+1)K+t$) and provides micro-operations (set, add, sub, mul, div, mod, indirect read and write) with Hoare-style specifications whose cost is bounded in terms of the bit length $W$ of the words involved and of $\log K$. It also contains the frame-copy loop, the input parser that stores the input words in a frame, and the output epilogue.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Mathlib
import Definitions.hex_15.hex_b0.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Sim
import Definitions.hex_c6.hex_59.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Util

namespace SubsetSumPartialMatch.SubsetSum
namespace VM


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


abbrev S1 (l : List Instr) : Block := Block.straight l

/-- Registers `x ∉ E` of frame `1` agree. -/
def RAgr (σ₀ σ : St) (E : List ℕ) : Prop := ∀ x, x ∉ E → σ 1 x = σ₀ 1 x

theorem RAgr.refl (σ : St) (E : List ℕ) : RAgr σ σ E := fun _ _ => rfl
theorem RAgr.trans {σ₀ σ σ' : St} {E : List ℕ} (h : RAgr σ₀ σ E) (h' : RAgr σ σ' E) :
    RAgr σ₀ σ' E := fun x hx => (h' x hx).trans (h x hx)
theorem RAgr.mono {σ₀ σ : St} {E E' : List ℕ} (h : RAgr σ₀ σ E) (hE : ∀ x ∈ E, x ∈ E') :
    RAgr σ₀ σ E' := fun x hx => h x (fun h' => hx (hE x h'))

@[simp] theorem vupd_reg_ne (σ : St) (r x : ℕ) (v : ℤ) (h : x ≠ r) : vupd σ 1 r v 1 x = σ 1 x := by
  rw [vupd_apply]; simp [h]

@[simp] theorem vupd_vupd_same (σ : St) (t i : ℕ) (v w : ℤ) :
    vupd (vupd σ t i v) t i w = vupd σ t i w := by
  funext t' i'; simp only [vupd_apply]; split_ifs <;> rfl

@[simp] theorem vupd_same (σ : St) (t i : ℕ) (v : ℤ) : vupd σ t i v t i = v := by
  rw [vupd_apply]; simp

theorem vupd_ne_t (σ : St) (t i t' i' : ℕ) (v : ℤ) (h : t' ≠ t) : vupd σ t i v t' i' = σ t' i' := by
  rw [vupd_apply]; simp [h]

/-! ## Frame copy: `F[td][i] := F[ts][i]` for `a ≤ i < a + n` -/

def fcopyBody (rs rd rC rV : ℕ) : Block := (S1 (pRd rV rs rC)).seq (S1 (pWr rd rC rV))

def fcopy (rs rd rC rR rV r1 : ℕ) : Block := vFor rC rR r1 (fcopyBody rs rd rC rV)

section Copy
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem VT_fcopy {rs rd rC rR rV r1 : ℕ} (hs : rs < 100) (hd : rd < 100) (hC : rC < 100)
    (hR : rR < 100) (hV : rV < 100) (h1 : r1 < 100)
    (d1 : rC ≠ rR) (d2 : rC ≠ r1) (d3 : rR ≠ r1) (d4 : rV ≠ rC) (d5 : rV ≠ rR) (d6 : rV ≠ r1)
    (d7 : rs ≠ rC) (d8 : rs ≠ rR) (d9 : rs ≠ rV) (d10 : rd ≠ rC) (d11 : rd ≠ rR) (d12 : rd ≠ rV)
    (ts td a n Wb : ℕ) (hts : 1 < ts) (htd : 1 < td) (hst : ts ≠ td) (htsK : ts < K) (htdK : td < K)
    (hWb : wordLen ((a + n : ℕ) : ℤ) ≤ Wb ∧ wordLen (ts : ℤ) ≤ Wb ∧ wordLen (td : ℤ) ≤ Wb) :
    VT K low ω (fcopy rs rd rC rR rV r1)
      (fun σ => σ 1 rs = ts ∧ σ 1 rd = td ∧ σ 1 rC = a ∧ σ 1 rR = n ∧ σ 1 r1 = 1 ∧
        ∀ i, a ≤ i → i < a + n → wordLen (σ ts i) ≤ Wb)
      (fun σ σ' => (∀ i, a ≤ i → i < a + n → σ' td i = σ ts i) ∧
        (∀ t i, t ≠ 1 → ¬ (t = td ∧ a ≤ i ∧ i < a + n) → σ' t i = σ t i) ∧
        RAgr σ σ' [rC, rR, rV] ∧ σ' 1 rC = a + n ∧ σ' 1 rR = 0)
      (fun _ => n * (2 * U K Wb + oFor K Wb) + 2 * oFor K Wb) := by
  let I : St → ℕ → St → Prop := fun σ₀ k σ =>
    σ₀ 1 rs = ts ∧ σ₀ 1 rd = td ∧ σ₀ 1 rC = a ∧ σ₀ 1 rR = n ∧
    (∀ i, a ≤ i → i < a + n → wordLen (σ₀ ts i) ≤ Wb) ∧
    (∀ i, a ≤ i → i < a + k → σ td i = σ₀ ts i) ∧
    (∀ t i, t ≠ 1 → ¬ (t = td ∧ a ≤ i ∧ i < a + k) → σ t i = σ₀ t i) ∧
    RAgr σ₀ σ [rC, rR, rV]
  have hfor := VT_for (K := K) (low := low) (ω := ω) hC hR h1 d1 d2 d3 (B := fcopyBody rs rd rC rV)
    n Wb I (2 * U K Wb) (by have := U_nonneg (K := K) Wb; linarith) ?hI ?hB
  · refine hfor.conseq ?_ ?_ ?_
    · rintro σ ⟨e1, e2, e3, e4, e5, hw⟩
      refine ⟨⟨e1, e2, e3, e4, hw, fun i h1 h2 => by omega, fun _ _ _ _ => rfl, RAgr.refl _ _⟩,
        e4, e5, by rw [e3]; positivity, ?_, ?_⟩
      · rw [e3]; push_cast at hWb ⊢; exact hWb.1
      · exact le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; push_cast; omega)) hWb.1
    · rintro σ σ' ⟨e1, e2, e3, e4, e5, hw⟩ ⟨⟨_, _, _, _, _, hcp, hfr, hag⟩, hrr, hrt, _⟩
      exact ⟨hcp, hfr, hag, by rw [hrt, e3], hrr⟩
    · intro _ _; exact le_rfl
  case hI =>
    rintro σ₀ k σ v w ⟨e1, e2, e3, e4, hw, hcp, hfr, hag⟩
    refine ⟨e1, e2, e3, e4, hw, fun i h1 h2 => ?_, fun t i ht hn => ?_, fun x hx => ?_⟩
    · rw [vupd_ne_t _ _ _ _ _ _ (by omega), vupd_ne_t _ _ _ _ _ _ (by omega)]; exact hcp i h1 h2
    · rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]; exact hfr t i ht hn
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [vupd_reg_ne _ _ _ _ hx.2.1, vupd_reg_ne _ _ _ _ hx.1]; exact hag x (by simp [hx.1, hx.2.1, hx.2.2])
  case hB =>
    intro σ₀ k hk
    let P₁ : St → Prop := fun σ => I σ₀ k σ ∧ σ 1 rR = ((n - k : ℕ) : ℤ) ∧
        σ 1 rC = σ₀ 1 rC + k ∧ σ 1 r1 = 1
    have key : ∀ σ, P₁ σ → σ 1 rs = ts ∧ σ 1 rd = td ∧ σ 1 rC = ((a + k : ℕ) : ℤ) := by
      rintro σ ⟨⟨e1, e2, e3, e4, hw, hcp, hfr, hag⟩, hrr, hrc, hr1⟩
      refine ⟨by rw [hag rs (by simp [d7, d8, d9])]; exact e1,
        by rw [hag rd (by simp [d10, d11, d12])]; exact e2, by rw [hrc, e3]; push_cast; ring⟩
    have hrd := (VT_rd (K := K) (low := low) (ω := ω) Wb rV rs rC hV hs hC).conseq (P' := P₁)
      (fun σ hP => by
        obtain ⟨k1, k2, k3⟩ := key σ hP
        obtain ⟨⟨e1, e2, e3, e4, hw, hcp, hfr, hag⟩, _, _, _⟩ := hP
        have hts' : σ ts (a + k) = σ₀ ts (a + k) := hfr ts (a + k) (by omega) (by omega)
        simp only [k1, k3, Int.toNat_natCast]
        refine ⟨by positivity, by exact_mod_cast htsK, by positivity, hWb.2.1,
          le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; omega)) hWb.1, ?_⟩
        rw [hts']; exact hw _ (by omega) (by omega))
      (fun _ _ _ h => h) (fun _ _ => le_rfl)
    have hwr := VT_wr (K := K) (low := low) (ω := ω) Wb rd rC rV hd hC hV
    have hseq := VT_seqF hrd hwr ?mid
    · refine hseq.conseq (fun σ h => h) ?_ (fun _ _ => by linarith)
      rintro σ σ' hP rfl
      obtain ⟨k1, k2, k3⟩ := key σ hP
      obtain ⟨⟨e1, e2, e3, e4, hw, hcp, hfr, hag⟩, hrr, hrc, hr1⟩ := hP
      have hts' : σ ts (a + k) = σ₀ ts (a + k) := hfr ts (a + k) (by omega) (by omega)
      have hform : vupd (vupd σ 1 rV (σ (σ 1 rs).toNat (σ 1 rC).toNat))
          ((vupd σ 1 rV (σ (σ 1 rs).toNat (σ 1 rC).toNat)) 1 rd).toNat
          ((vupd σ 1 rV (σ (σ 1 rs).toNat (σ 1 rC).toNat)) 1 rC).toNat
          ((vupd σ 1 rV (σ (σ 1 rs).toNat (σ 1 rC).toNat)) 1 rV) =
          vupd (vupd σ 1 rV (σ ts (a + k))) td (a + k) (σ ts (a + k)) := by
        simp only [vupd_reg_ne _ _ _ _ d12, vupd_reg_ne _ _ _ _ d4.symm, vupd_same, k1, k2, k3,
          Int.toNat_natCast]
      rw [hform]
      have h1td : (1 : ℕ) ≠ td := by omega
      refine ⟨⟨e1, e2, e3, e4, hw, fun i h1 h2 => ?_, fun t i ht hn => ?_, fun x hx => ?_⟩,
        ?_, ?_, ?_⟩
      · rw [vupd_apply]
        split_ifs with h
        · rw [h.2, hts']
        · rw [vupd_ne_t _ _ _ _ _ _ h1td.symm]
          exact hcp i h1 (by omega)
      · rw [vupd_apply]
        split_ifs with h
        · exact absurd ⟨h.1, by omega, by omega⟩ hn
        · rw [vupd_ne_t _ _ _ _ _ _ ht]
          exact hfr t i ht (fun ⟨h1, h2, h3⟩ => hn ⟨h1, h2, by omega⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ hx.2.2]
        exact hag x (by simp [hx.1, hx.2.1, hx.2.2])
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ d5.symm]
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ d4.symm]
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ d6.symm]; exact hr1
    · intro σ hP
      obtain ⟨k1, k2, k3⟩ := key σ hP
      obtain ⟨⟨e1, e2, e3, e4, hw, hcp, hfr, hag⟩, hrr, hrc, hr1⟩ := hP
      have hts' : σ ts (a + k) = σ₀ ts (a + k) := hfr ts (a + k) (by omega) (by omega)
      simp only [vupd_reg_ne _ _ _ _ d12, vupd_reg_ne _ _ _ _ d4.symm, vupd_same, k2, k3,
        Int.toNat_natCast]
      refine ⟨by positivity, by exact_mod_cast htdK, by positivity, hWb.2.2,
        le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; omega)) hWb.1, ?_⟩
      rw [k1, Int.toNat_natCast, hts']; exact hw _ (by omega) (by omega)

end Copy


/-! ## Prologue -/

def saveCode : ℕ → List Instr
  | 0 => []
  | t + 1 => saveCode t ++ [Instr.add 0 0 1, Instr.store 0 (t + 2)]

def pro1 : List Instr := [Instr.add 0 0 0, Instr.add 0 0 0, Instr.add 0 0 0, Instr.store 0 1,
  Instr.const 1 1]

def pro2a : List Instr := [Instr.const 1 8, Instr.sub 0 0 1, Instr.div 0 0 1,
  Instr.const 1 16, Instr.add 2 0 1, Instr.mul 3 2 2, Instr.mul 3 3 2,
  Instr.const 4 11, Instr.mul 4 4 3, Instr.const 5 1, Instr.add 4 4 5]

def pro2b : List Instr := [Instr.store 4 0, Instr.const 4 0, Instr.add 0 3 4]

def pro2 : List Instr := pro2a ++ pro2b

theorem adr_small {k : ℕ} (hk : k ≤ 20) : adrLen k ≤ 21 := by
  have := adrLen_le_self k; omega

theorem wl_nat_mono {x y : ℕ} (h : x ≤ y) : wordLen (x : ℤ) ≤ wordLen (y : ℤ) :=
  wordLen_mono (by simp only [Int.natAbs_natCast]; exact h)

theorem pro1_exec (ω : ℕ → Bool) (c : Config) (L : ℕ) (hL : c.mem 0 = L) (hL2 : 2 ≤ L) :
    (execs pro1 ω c).mem =
      Function.update (Function.update (Function.update c.mem 0 ((8 * L : ℕ) : ℤ)) (8 * L)
        (c.mem 1)) 1 1 ∧
    (execs pro1 ω c).coins = c.coins ∧
    (execs pro1 ω c).cost ≤ c.cost + 8 * wordLen ((8 * L : ℕ) : ℤ) + wordLen (c.mem 1) + 300 := by
  simp only [pro1, execs_cons, execs_nil, exec, Config.write]
  simp only [Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne,
    one_ne_zero, Function.update_idem, hL]
  have e : ((L : ℤ) + L + (L + L) + (L + L + (L + L))) = ((8 * L : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((L : ℤ) + L + (L + L)) = ((4 * L : ℕ) : ℤ) := by push_cast; ring
  have e3 : ((L : ℤ) + L) = ((2 * L : ℕ) : ℤ) := by push_cast; ring
  rw [e, Int.natAbs_natCast]
  refine ⟨rfl, trivial, ?_⟩
  rw [e2, e3]
  have := wl_nat_mono (show L ≤ 8 * L by omega)
  have := wl_nat_mono (show 2 * L ≤ 8 * L by omega)
  have := wl_nat_mono (show 4 * L ≤ 8 * L by omega)
  have := adr_small (k := 0) (by omega)
  have := adr_small (k := 1) (by omega)
  have w1 : wordLen (1 : ℤ) = 2 := wordLen_one
  omega

theorem save_exec (ω : ℕ → Bool) (X Wi : ℕ) (hX : 10 ≤ X) : ∀ t, t ≤ 8 → ∀ c : Config,
    c.mem 0 = X → c.mem 1 = 1 → (∀ k, 2 ≤ k → k ≤ 9 → wordLen (c.mem k) ≤ Wi) →
    (execs (saveCode t) ω c).mem = (fun a => if a = 0 then ((X + t : ℕ) : ℤ)
      else if X + 1 ≤ a ∧ a ≤ X + t then c.mem (a - X + 1) else c.mem a) ∧
    (execs (saveCode t) ω c).coins = c.coins ∧
    (execs (saveCode t) ω c).cost ≤ c.cost + t * (2 * wordLen ((X + 8 : ℕ) : ℤ) + Wi + 200)
  | 0, _, c, h0, _, _ => by
    simp only [saveCode, execs_nil]
    refine ⟨?_, by simp, by simp⟩
    funext a
    split_ifs with h1 h2
    · subst h1; simpa using h0
    · omega
    · rfl
  | t + 1, ht, c, h0, h1, hW => by
    obtain ⟨m, co, k⟩ := save_exec ω X Wi hX t (by omega) c h0 h1 hW
    simp only [saveCode, execs_append, execs_cons, execs_nil, exec, Config.write, m]
    have hn1 : ¬ ((1 : ℕ) = 0) := by omega
    have hn2 : ¬ (X + 1 ≤ 1 ∧ 1 ≤ X + t) := by omega
    have hn3 : ¬ ((t + 2 : ℕ) = 0) := by omega
    have hn4 : ¬ (X + 1 ≤ t + 2 ∧ t + 2 ≤ X + t) := by omega
    simp only [Function.update_self, hn1, hn2, hn3, hn4, if_false, if_true, h1]
    have e : (((X + t : ℕ) : ℤ) + 1).natAbs = X + (t + 1) := by omega
    rw [e]
    refine ⟨?_, co, ?_⟩
    · funext a
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | contradiction | omega | (congr 1; omega) | (push_cast; ring_nf)
    · simp only [Function.update_apply, hn3, hn4, if_false]
      have e2 : ((X + t : ℕ) : ℤ) + 1 = ((X + (t + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [e2]
      have := wl_nat_mono (show X + t ≤ X + 8 by omega)
      have := wl_nat_mono (show X + (t + 1) ≤ X + 8 by omega)
      have := adr_small (k := 0) (by omega)
      have := adr_small (k := 1) (by omega)
      have := adr_small (k := t + 2) (by omega)
      have w1 : wordLen (1 : ℤ) = 2 := wordLen_one
      have := hW (t + 2) (by omega) (by omega)
      have e3 : (t + 1) * (2 * wordLen ((X + 8 : ℕ) : ℤ) + Wi + 200) =
          t * (2 * wordLen ((X + 8 : ℕ) : ℤ) + Wi + 200) + (2 * wordLen ((X + 8 : ℕ) : ℤ) + Wi + 200) := by ring
      rw [e3]
      omega

/-- The frame scale chosen by the prologue. -/
def Kof (L : ℕ) : ℕ := (L + 16) ^ 3

theorem pro2a_exec (ω : ℕ → Bool) (c : Config) (L : ℕ) (hL : c.mem 0 = ((8 * L + 8 : ℕ) : ℤ)) :
    (execs pro2a ω c).mem = Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update c.mem 1 16) 0 (L : ℤ)) 2 ((L + 16 : ℕ) : ℤ)) 3
        (Kof L : ℤ)) 4 ((11 * Kof L + 1 : ℕ) : ℤ)) 5 1 ∧
    (execs pro2a ω c).coins = c.coins ∧
    (execs pro2a ω c).cost ≤ c.cost + 30 * (wordLen ((12 * Kof L : ℕ) : ℤ) + 21) ^ 2 := by
  have eL : (((8 * L + 8 : ℕ) : ℤ) - 8) / 8 = (L : ℤ) := by push_cast; omega
  simp only [pro2a, execs_cons, execs_nil, exec, Config.write]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne, Function.update_idem,
    hL, eL]
  have eK : ((L : ℤ) + 16) * (L + 16) * (L + 16) = (Kof L : ℤ) := by simp only [Kof]; push_cast; ring
  have eK2 : ((L : ℤ) + 16) * (L + 16) = ((L + 16) ^ 2 : ℕ) := by push_cast; ring
  rw [eK]
  refine ⟨?_, trivial, ?_⟩
  · funext a
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega | (push_cast; ring)
  · rw [eK2]
    have hK : (L + 16) ^ 2 * (L + 16) = Kof L := by simp only [Kof]; ring
    have hK1 : L + 16 ≤ (L + 16) ^ 2 := by nlinarith
    have hK2 : (L + 16) ^ 2 ≤ Kof L := by rw [← hK]; nlinarith
    set W := wordLen ((12 * Kof L : ℕ) : ℤ)
    have b1 : ∀ x : ℕ, x ≤ 12 * Kof L → wordLen (x : ℤ) ≤ W := fun x hx => wl_nat_mono hx
    have v1 := b1 (8 * L + 8) (by nlinarith)
    have v2 : wordLen (((8 * L + 8 : ℕ) : ℤ) - 8) ≤ W := by
      have : ((8 * L + 8 : ℕ) : ℤ) - 8 = ((8 * L : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact b1 _ (by nlinarith)
    have v3 := b1 L (by nlinarith)
    have v4 : wordLen ((L : ℤ) + 16) ≤ W := by
      have : (L : ℤ) + 16 = ((L + 16 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact b1 _ (by nlinarith)
    have v5 := b1 ((L + 16) ^ 2) (by nlinarith)
    have v6 := b1 (Kof L) (by nlinarith)
    have v7 : wordLen (11 * (Kof L : ℤ)) ≤ W := by
      have : 11 * (Kof L : ℤ) = ((11 * Kof L : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact b1 _ (by nlinarith)
    have v8 : wordLen (11 * (Kof L : ℤ) + 1) ≤ W := by
      have : 11 * (Kof L : ℤ) + 1 = ((11 * Kof L + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; have : 1 ≤ Kof L := by unfold Kof; exact Nat.one_le_pow _ _ (by omega)
      exact b1 _ (by omega)
    have c8 : wordLen (8 : ℤ) = 5 := by decide
    have c16 : wordLen (16 : ℤ) = 6 := by decide
    have c11 : wordLen (11 : ℤ) = 5 := by decide
    have c1 : wordLen (1 : ℤ) = 2 := by decide
    have a0 := adr_small (k := 0) (by omega)
    have a1 := adr_small (k := 1) (by omega)
    have a2 := adr_small (k := 2) (by omega)
    have a3 := adr_small (k := 3) (by omega)
    have a4 := adr_small (k := 4) (by omega)
    have a5 := adr_small (k := 5) (by omega)
    have m1 : wordLen (((8 * L + 8 : ℕ) : ℤ) - 8) * 5 ≤ 5 * W := by nlinarith
    have m2 : wordLen ((L : ℤ) + 16) * wordLen ((L : ℤ) + 16) ≤ W * W := Nat.mul_le_mul v4 v4
    have m3 : wordLen (((L + 16) ^ 2 : ℕ) : ℤ) * wordLen ((L : ℤ) + 16) ≤ W * W := Nat.mul_le_mul v5 v4
    have m4 : 5 * wordLen ((Kof L : ℤ)) ≤ 5 * W := by omega
    rw [c8, c16, c11, c1]
    have hsq : (W + 21) ^ 2 = W * W + 42 * W + 441 := by ring
    rw [hsq]
    clear_value W
    clear eK eK2 hK hK1 hK2 b1 hL eL
    generalize wordLen (((8 * L + 8 : ℕ) : ℤ) - 8) = x1 at *
    generalize wordLen ((L : ℤ) + 16) = x2 at *
    generalize wordLen (((L + 16) ^ 2 : ℕ) : ℤ) = x3 at *
    generalize wordLen ((Kof L : ℤ)) = x4 at *
    generalize W * W = WW at *
    omega

theorem pro2b_exec (ω : ℕ → Bool) (c : Config) (L : ℕ) (h4 : c.mem 4 = ((11 * Kof L + 1 : ℕ) : ℤ))
    (h0 : c.mem 0 = L) (h3 : c.mem 3 = Kof L) :
    (execs pro2b ω c).mem = Function.update (Function.update (Function.update c.mem
      (11 * Kof L + 1) (L : ℤ)) 4 0) 0 (Kof L : ℤ) ∧
    (execs pro2b ω c).coins = c.coins ∧
    (execs pro2b ω c).cost ≤ c.cost + 3 * wordLen ((12 * Kof L : ℕ) : ℤ) + 200 := by
  have hK1 : 1 ≤ Kof L := by unfold Kof; exact Nat.one_le_pow _ _ (by omega)
  have hLK : L < Kof L := by
    unfold Kof; nlinarith [Nat.one_le_pow 2 (L + 16) (by omega)]
  have n3 : (3 : ℕ) ≠ 11 * Kof L + 1 := by omega
  have n4 : (4 : ℕ) ≠ 11 * Kof L + 1 := by omega
  have n0 : (0 : ℕ) ≠ 11 * Kof L + 1 := by omega
  simp only [pro2b, execs_cons, execs_nil, exec, Config.write, h4, h0, Int.natAbs_natCast]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne]
  rw [Function.update_of_ne n3, h3, add_zero]
  refine ⟨rfl, trivial, ?_⟩
  have := wl_nat_mono (show 11 * Kof L + 1 ≤ 12 * Kof L by omega)
  have := wl_nat_mono (show L ≤ 12 * Kof L by omega)
  have := wl_nat_mono (show Kof L ≤ 12 * Kof L by omega)
  have a0 := adr_small (k := 0) (by omega)
  have a3 := adr_small (k := 3) (by omega)
  have a4 := adr_small (k := 4) (by omega)
  have : wordLen (0 : ℤ) = 1 := wordLen_zero
  omega

theorem wordLen_initMem_le (inp : List ℤ) (k : ℕ) (hk : 1 ≤ k) :
    wordLen (initMem inp k) ≤ wordsLen inp + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  show wordLen (inp.getD j 0) ≤ wordsLen inp + 1
  by_cases hj : j < inp.length
  · rw [List.getD_eq_getElem _ _ hj]
    have : wordLen inp[j] ≤ wordsLen inp :=
      List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hj))
    omega
  · rw [List.getD_eq_default _ _ (by omega), wordLen_zero]; omega

theorem Kof_gt (L : ℕ) : 8 * L + 8 < Kof L := by
  unfold Kof
  have h1 : 16 * (L + 16) ≤ (L + 16) * (L + 16) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (L + 16) * (L + 16) * 1 ≤ (L + 16) * (L + 16) * (L + 16) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [pow_three]; nlinarith

def proCode : List Instr := pro1 ++ saveCode 8 ++ pro2a ++ pro2b

/-- The memory after the prologue, at addresses `a ≥ 6`. -/
theorem pro_exec (ω : ℕ → Bool) (inp : List ℤ) (hL : 2 ≤ inp.length) :
    let L := inp.length
    let m := (execs proCode ω (initConfig inp)).mem
    m 0 = Kof L ∧
    (∀ a, 6 ≤ a → m a = if a = 11 * Kof L + 1 then (L : ℤ)
        else if 8 * L ≤ a ∧ a ≤ 8 * L + 8 then initMem inp (a - 8 * L + 1) else initMem inp a) ∧
    (execs proCode ω (initConfig inp)).coins = 0 ∧
    (execs proCode ω (initConfig inp)).cost ≤ 50 * (wordLen ((12 * Kof inp.length : ℕ) : ℤ) +
      wordsLen inp + 30) ^ 2 := by
  intro L m
  have hm0 : (initConfig inp).mem 0 = (L : ℤ) := rfl
  have hmdef : m = (execs proCode ω (initConfig inp)).mem := rfl
  have hLdef : L = inp.length := rfl
  clear_value m L
  subst hmdef
  have hL' : 2 ≤ L := hLdef ▸ hL
  obtain ⟨m1, o1, k1⟩ := pro1_exec ω (initConfig inp) L hm0 hL'
  set c1 := execs pro1 ω (initConfig inp)
  have hWi : ∀ k, 1 ≤ k → wordLen (initMem inp k) ≤ wordsLen inp + 1 := fun k hk =>
    wordLen_initMem_le inp k hk
  have c1_0 : c1.mem 0 = ((8 * L : ℕ) : ℤ) := by
    rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have c1_1 : c1.mem 1 = 1 := by rw [m1]; simp
  have c1_k : ∀ k, 2 ≤ k → k ≤ 9 → c1.mem k = initMem inp k := by
    intro k h2 h9
    rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; rfl
  obtain ⟨m2, o2, k2⟩ := save_exec ω (8 * L) (wordsLen inp + 1) (by omega) 8 le_rfl c1 c1_0 c1_1
    (fun k h2 h9 => by rw [c1_k k h2 h9]; exact hWi k (by omega))
  set c2 := execs (saveCode 8) ω c1
  have c2_0 : c2.mem 0 = ((8 * L + 8 : ℕ) : ℤ) := by rw [m2]; simp
  obtain ⟨m3, o3, k3⟩ := pro2a_exec ω c2 L c2_0
  set c3 := execs pro2a ω c2
  have c3_4 : c3.mem 4 = ((11 * Kof L + 1 : ℕ) : ℤ) := by
    rw [m3, Function.update_of_ne (by omega), Function.update_self]
  have c3_0 : c3.mem 0 = (L : ℤ) := by
    rw [m3]; simp (disch := decide) only [Function.update_of_ne, Function.update_self]
  have c3_3 : c3.mem 3 = (Kof L : ℤ) := by
    rw [m3]; simp (disch := decide) only [Function.update_of_ne, Function.update_self]
  obtain ⟨m4, o4, k4⟩ := pro2b_exec ω c3 L c3_4 c3_0 c3_3
  have hexe : execs proCode ω (initConfig inp) = execs pro2b ω c3 := by
    simp only [proCode, execs_append]; rfl
  have hK8 : 8 * L + 8 < Kof L := Kof_gt L
  have hK1 : L < Kof L := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (execs proCode ω (initConfig inp)).mem 0 = _
    rw [hexe, m4, Function.update_self]
  · intro a ha
    show (execs proCode ω (initConfig inp)).mem a = _
    rw [hexe, m4, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hk : a = 11 * Kof L + 1
    · subst hk; rw [Function.update_self, if_pos rfl]
    rw [Function.update_of_ne hk, if_neg hk, m3]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), m2]
    simp only [show a ≠ 0 by omega, if_false]
    by_cases hs : 8 * L + 1 ≤ a ∧ a ≤ 8 * L + 8
    · rw [if_pos hs, if_pos ⟨by omega, hs.2⟩, c1_k _ (by omega) (by omega)]
    · rw [if_neg hs, m1, Function.update_of_ne (by omega)]
      by_cases h8 : a = 8 * L
      · subst h8; rw [Function.update_self, if_pos ⟨le_rfl, by omega⟩]
        show initMem inp 1 = initMem inp (8 * L - 8 * L + 1); simp
      · rw [Function.update_of_ne h8, Function.update_of_ne (by omega),
          if_neg (fun h => hs ⟨by omega, h.2⟩)]
        rfl
  · show (execs proCode ω (initConfig inp)).coins = 0
    rw [hexe, o4, o3, o2, o1]; rfl
  · show (execs proCode ω (initConfig inp)).cost ≤ _
    rw [hexe]
    have e0 : (initConfig inp).cost = 0 := rfl
    have w1 := wl_nat_mono (show 8 * L ≤ 12 * Kof L by omega)
    have w2 := wl_nat_mono (show 8 * L + 8 ≤ 12 * Kof L by omega)
    have w3 := hWi 1 le_rfl
    have hm1 : (initConfig inp).mem 1 = initMem inp 1 := rfl
    rw [hm1] at k1
    rw [e0] at k1
    rw [← hLdef]
    clear m1 m2 m3 m4 c1_k c3_4 c3_0 c3_3 hexe c1_0 c1_1 c2_0
    generalize wordLen ((12 * Kof L : ℕ) : ℤ) = W at *
    generalize wordsLen inp = Wi at *
    generalize wordLen ((8 * L : ℕ) : ℤ) = x1 at *
    generalize wordLen ((8 * L + 8 : ℕ) : ℤ) = x2 at *
    generalize wordLen (initMem inp 1) = x3 at *
    have hsq : (W + Wi + 30) ^ 2 = W * W + Wi * Wi + 2 * W * Wi + 60 * W + 60 * Wi + 900 := by ring
    have hsq2 : (W + 21) ^ 2 = W * W + 42 * W + 441 := by ring
    rw [hsq] at ⊢; rw [hsq2] at k3
    nlinarith



/-! ## Epilogue: copy the output frame to the output cells -/

def epiBody : List Instr := [Instr.load 3 2, Instr.store 1 3, Instr.add 2 2 0, Instr.add 1 1 4]

theorem epiBody_exec (ω : ℕ → Bool) (c : Config) (A k K : ℕ) (h2 : c.mem 2 = (A : ℤ))
    (h1 : c.mem 1 = ((10 + k : ℕ) : ℤ)) (h0 : c.mem 0 = (K : ℤ)) (h4 : c.mem 4 = 1)
    (hA : 10 + k < A) :
    (execs epiBody ω c).mem = Function.update (Function.update (Function.update
      (Function.update c.mem 3 (c.mem A)) (10 + k) (c.mem A)) 2 ((A + K : ℕ) : ℤ)) 1
        ((10 + k + 1 : ℕ) : ℤ) ∧
    (execs epiBody ω c).coins = c.coins ∧
    (execs epiBody ω c).cost ≤ c.cost + 2 * wordLen ((A + K : ℕ) : ℤ) + 2 * wordLen (c.mem A) +
      2 * wordLen ((10 + k + 1 : ℕ) : ℤ) + wordLen (K : ℤ) + 300 := by
  have n2 : (2 : ℕ) ≠ 10 + k := by omega
  have n0 : (0 : ℕ) ≠ 10 + k := by omega
  have n1 : (1 : ℕ) ≠ 10 + k := by omega
  have n4 : (4 : ℕ) ≠ 10 + k := by omega
  have n3 : (3 : ℕ) ≠ 10 + k := by omega
  have nA3 : A ≠ 3 := by omega
  simp only [epiBody, execs_cons, execs_nil, exec, Config.write, h2, Int.natAbs_natCast]
  simp only [Function.update_self, Function.update_of_ne nA3]
  rw [Function.update_of_ne (show (1:ℕ) ≠ 3 by decide), h1, Int.natAbs_natCast,
    Function.update_of_ne n2, Function.update_of_ne (show (2:ℕ) ≠ 3 by decide), h2,
    Function.update_of_ne n0, Function.update_of_ne (show (0:ℕ) ≠ 3 by decide), h0,
    Function.update_of_ne (show (1:ℕ) ≠ 2 by decide), Function.update_of_ne n1,
    Function.update_of_ne (show (1:ℕ) ≠ 3 by decide), h1,
    Function.update_of_ne (show (4:ℕ) ≠ 2 by decide), Function.update_of_ne n4,
    Function.update_of_ne (show (4:ℕ) ≠ 3 by decide), h4]
  have e1 : (A : ℤ) + K = ((A + K : ℕ) : ℤ) := by push_cast; ring
  have e2 : ((10 + k : ℕ) : ℤ) + 1 = ((10 + k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2]
  refine ⟨rfl, trivial, ?_⟩
  have := wl_nat_mono (show A ≤ A + K by omega)
  have := wl_nat_mono (show 10 + k ≤ 10 + k + 1 by omega)
  have := adr_small (k := 0) (by omega)
  have := adr_small (k := 1) (by omega)
  have := adr_small (k := 2) (by omega)
  have := adr_small (k := 3) (by omega)
  have := adr_small (k := 4) (by omega)
  have : wordLen (1 : ℤ) = 2 := wordLen_one
  omega

def epiInv (K t : ℕ) (c₀ : Config) (k : ℕ) (c : Config) : Prop :=
  c.mem 0 = K ∧ c.mem 6 = t ∧ c.mem 1 = ((10 + k : ℕ) : ℤ) ∧ c.mem 4 = 1 ∧
    c.mem 2 = ((frameAddr K t (10 + k) : ℕ) : ℤ) ∧
    (∀ i < k, c.mem (10 + i) = c₀.mem (frameAddr K t (10 + i))) ∧
    (∀ a, K ≤ a → c.mem a = c₀.mem a)

theorem spec_epiLoop (ω : ℕ → Bool) (K t n Wv : ℕ) (htK : t < K) (hnK : 10 + n < K) :
    Spec ω (Block.forDown 7 4 (Block.straight epiBody))
      (fun c => epiInv K t c 0 c ∧ c.mem 7 = n ∧ c.mem 4 = 1 ∧
        ∀ i < n, wordLen (c.mem (frameAddr K t (10 + i))) ≤ Wv)
      (fun c c' => epiInv K t c n c' ∧ c'.coins = c.coins ∧
        c'.cost ≤ c.cost + n * (2 * wordLen (((n + 13) * K : ℕ) : ℤ) + 2 * Wv +
          2 * wordLen (((n + 13) * K : ℕ) : ℤ) + wordLen (((n + 13) * K : ℕ) : ℤ) + 300 +
          forCost 7 4 n) + (adrLen 7 + 3)) := by
  set Wa := wordLen (((n + 13) * K : ℕ) : ℤ)
  let I : Config → ℕ → Config → Prop := fun c₀ k c => epiInv K t c₀ k c ∧
    ∀ i < n, wordLen (c₀.mem (frameAddr K t (10 + i))) ≤ Wv
  have h := spec_forDown (ω := ω) (rn := 7) (r1 := 4) (B := Block.straight epiBody)
    (by decide) n I (2 * Wa + 2 * Wv + 2 * Wa + Wa + 300) ?hI ?hbody
  · refine h.conseq (fun c _ ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h4⟩, h2, h3⟩) ?_
    rintro c c' _ _ _ ⟨⟨hI, _⟩, _, _, hco, hcost⟩
    exact ⟨hI, hco, hcost⟩
  case hI =>
    rintro c₀ k c c' ⟨⟨h0, h6, h1, h4, h2, hcp, hfr⟩, hw⟩ hsame _
    refine ⟨⟨by rw [hsame 0 (by decide)]; exact h0, by rw [hsame 6 (by decide)]; exact h6,
      by rw [hsame 1 (by decide)]; exact h1, by rw [hsame 4 (by decide)]; exact h4,
      by rw [hsame 2 (by decide)]; exact h2, fun i hi => by rw [hsame _ (by omega)]; exact hcp i hi,
      fun a ha => by rw [hsame a (by omega)]; exact hfr a ha⟩, hw⟩
  case hbody =>
    intro c₀ k hk
    refine (spec_straight ω epiBody (by simp [epiBody, Instr.NonJump])).conseq
      (fun _ _ _ => trivial) ?_
    rintro c c' _ _ ⟨⟨⟨h0, h6, h1, h4, h2, hcp, hfr⟩, hw⟩, h7, _⟩ rfl
    have hA : 10 + k < frameAddr K t (10 + k) := by
      have := le_frameAddr K t (10 + k); omega
    obtain ⟨m, co, ct⟩ := epiBody_exec ω c (frameAddr K t (10 + k)) k K h2 h1 h0 h4 hA
    have hval : c.mem (frameAddr K t (10 + k)) = c₀.mem (frameAddr K t (10 + k)) :=
      hfr _ (le_frameAddr K t _)
    have hfa : frameAddr K t (10 + k) + K = frameAddr K t (10 + (k + 1)) := by
      unfold frameAddr; ring
    simp only []
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hw⟩, ?_, ?_, co, ?_⟩
    · rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact h0
    · rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact h6
    · rw [m, Function.update_self]; rfl
    · rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact h4
    · rw [m, Function.update_of_ne (by decide), Function.update_self, hfa]
    · intro i hi
      rw [m, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self, hval]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hcp i (by omega)
    · intro a ha
      rw [m]; simp (disch := omega) only [Function.update_of_ne]; exact hfr a ha
    · rw [m]; simp (disch := omega) only [Function.update_of_ne, h7]
    · rw [m]; simp (disch := omega) only [Function.update_of_ne, h4]
    · have w1 : wordLen ((frameAddr K t (10 + k) + K : ℕ) : ℤ) ≤ Wa := wl_nat_mono (by
        unfold frameAddr; nlinarith)
      have w2 : wordLen ((10 + k + 1 : ℕ) : ℤ) ≤ Wa := wl_nat_mono (by nlinarith)
      have w3 : wordLen (K : ℤ) ≤ Wa := wl_nat_mono (by nlinarith)
      have w4 : wordLen (c.mem (frameAddr K t (10 + k))) ≤ Wv := by rw [hval]; exact hw k hk
      show (execs epiBody ω c).cost ≤ c.cost + (2 * Wa + 2 * Wv + 2 * Wa + Wa + 300)
      rw [hfa] at ct
      have w1' : wordLen ((frameAddr K t (10 + (k + 1)) : ℕ) : ℤ) ≤ Wa := by rw [← hfa]; exact w1
      clear_value Wa
      generalize wordLen ((frameAddr K t (10 + (k + 1)) : ℕ) : ℤ) = x1 at *
      generalize wordLen (c.mem (frameAddr K t (10 + k))) = x2 at *
      generalize wordLen ((10 + k + 1 : ℕ) : ℤ) = x3 at *
      generalize wordLen (K : ℤ) = x4 at *
      clear * - ct w1' w2 w3 w4
      generalize (execs epiBody ω c).cost = y at *
      linarith

def tailA1 : List Instr := [Instr.const 9 10, Instr.mul 9 9 0, Instr.add 9 9 6]

def subsFrom : ℕ → List Instr
  | 0 => []
  | j + 1 => Instr.sub j (j + 1) 0 :: subsFrom j

def loadsUpTo : ℕ → List Instr
  | 0 => []
  | j + 1 => loadsUpTo j ++ [Instr.load j j]

theorem frameAddr_succ_sub (K t d : ℕ) :
    ((frameAddr K t (d + 1) : ℕ) : ℤ) - (K : ℤ) = ((frameAddr K t d : ℕ) : ℤ) := by
  unfold frameAddr; push_cast; ring

theorem tailA1_exec (ω : ℕ → Bool) (c : Config) (K t : ℕ) (h0 : c.mem 0 = K) (h6 : c.mem 6 = t) :
    (execs tailA1 ω c).mem = Function.update c.mem 9 ((frameAddr K t 9 : ℕ) : ℤ) ∧
    (execs tailA1 ω c).coins = c.coins ∧
    (execs tailA1 ω c).cost ≤ c.cost + 8 * wordLen ((frameAddr K t 9 : ℕ) : ℤ) + 200 := by
  simp only [tailA1, execs_cons, execs_nil, exec, Config.write]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne, Function.update_idem,
    h0, h6]
  have e : (10 : ℤ) * K + t = ((frameAddr K t 9 : ℕ) : ℤ) := by unfold frameAddr; push_cast; ring
  rw [e]
  refine ⟨rfl, trivial, ?_⟩
  have w1 := wl_nat_mono (show K ≤ frameAddr K t 9 by unfold frameAddr; nlinarith)
  have w2 := wl_nat_mono (show 10 * K ≤ frameAddr K t 9 by unfold frameAddr; nlinarith)
  have w3 := wl_nat_mono (show t ≤ frameAddr K t 9 by unfold frameAddr; nlinarith)
  have e2 : (10 : ℤ) * K = ((10 * K : ℕ) : ℤ) := by push_cast; ring
  rw [e2]
  have c10 : wordLen (10 : ℤ) = 5 := by decide
  rw [c10]
  have := adr_small (k := 0) (by omega)
  have := adr_small (k := 6) (by omega)
  have := adr_small (k := 9) (by omega)
  generalize wordLen ((frameAddr K t 9 : ℕ) : ℤ) = W at *
  generalize wordLen (K : ℤ) = x at *
  generalize wordLen ((10 * K : ℕ) : ℤ) = y at *
  generalize wordLen (t : ℤ) = z at *
  linarith

theorem subs_exec (ω : ℕ → Bool) (K t : ℕ) (hK : 10 ≤ K) : ∀ j, j ≤ 9 → ∀ c : Config,
    (1 ≤ j → c.mem 0 = K) → c.mem j = ((frameAddr K t j : ℕ) : ℤ) →
    (∀ a, a ≤ j → (execs (subsFrom j) ω c).mem a = ((frameAddr K t a : ℕ) : ℤ)) ∧
    (∀ a, j < a → (execs (subsFrom j) ω c).mem a = c.mem a) ∧
    (execs (subsFrom j) ω c).coins = c.coins ∧
    (execs (subsFrom j) ω c).cost ≤ c.cost + j * (2 * wordLen ((frameAddr K t 9 : ℕ) : ℤ) + 100)
  | 0, _, c, _, hj => by
    refine ⟨fun a ha => ?_, fun a _ => rfl, rfl, by simp [subsFrom]⟩
    have : a = 0 := by omega
    subst this; exact hj
  | j + 1, hj9, c, h0, hj => by
    have h0' := h0 (by omega)
    set c' := exec (Instr.sub j (j + 1) 0) ω c with hc'
    have m' : c'.mem = Function.update c.mem j ((frameAddr K t j : ℕ) : ℤ) := by
      simp only [hc', exec, Config.write, hj, h0', frameAddr_succ_sub]
    have k' : c'.cost = c.cost + (1 + adrLen j + adrLen (j + 1) + adrLen 0 +
        wordLen ((frameAddr K t (j + 1) : ℕ) : ℤ) + wordLen (K : ℤ)) := by
      simp only [hc', exec, Config.write, hj, h0']
    have o' : c'.coins = c.coins := rfl
    obtain ⟨r1, r2, r3, r4⟩ := subs_exec ω K t hK j (by omega) c'
      (fun hj1 => by rw [m', Function.update_of_ne (by omega)]; exact h0')
      (by rw [m', Function.update_self])
    have hex : execs (subsFrom (j + 1)) ω c = execs (subsFrom j) ω c' := rfl
    rw [hex]
    refine ⟨fun a ha => ?_, fun a ha => ?_, by rw [r3, o'], ?_⟩
    · by_cases haj : a ≤ j
      · exact r1 a haj
      · have : a = j + 1 := by omega
        subst this; rw [r2 _ (by omega), m', Function.update_of_ne (by omega), hj]
    · rw [r2 _ (by omega), m', Function.update_of_ne (by omega)]
    · have w1 := wl_nat_mono (show frameAddr K t (j + 1) ≤ frameAddr K t 9 by
        unfold frameAddr; nlinarith)
      have w2 := wl_nat_mono (show K ≤ frameAddr K t 9 by unfold frameAddr; nlinarith)
      have := adr_small (k := 0) (by omega)
      have := adr_small (k := j) (by omega)
      have := adr_small (k := j + 1) (by omega)
      rw [k'] at r4
      have e : (j + 1) * (2 * wordLen ((frameAddr K t 9 : ℕ) : ℤ) + 100) =
        j * (2 * wordLen ((frameAddr K t 9 : ℕ) : ℤ) + 100) +
          (2 * wordLen ((frameAddr K t 9 : ℕ) : ℤ) + 100) := by ring
      rw [e]
      generalize (execs (subsFrom j) ω c').cost = y at *
      generalize wordLen ((frameAddr K t 9 : ℕ) : ℤ) = W at *
      generalize j * (2 * W + 100) = z at *
      generalize wordLen ((frameAddr K t (j + 1) : ℕ) : ℤ) = x1 at *
      generalize wordLen (K : ℤ) = x2 at *
      linarith

theorem loads_exec (ω : ℕ → Bool) (K t Wv : ℕ) (hK : 10 ≤ K) (c : Config)
    (hc : ∀ a, a < 10 → c.mem a = ((frameAddr K t a : ℕ) : ℤ))
    (hv : ∀ a, a < 10 → wordLen (c.mem (frameAddr K t a)) ≤ Wv) : ∀ j, j ≤ 10 →
    (∀ a, a < j → (execs (loadsUpTo j) ω c).mem a = c.mem (frameAddr K t a)) ∧
    (∀ a, j ≤ a → (execs (loadsUpTo j) ω c).mem a = c.mem a) ∧
    (execs (loadsUpTo j) ω c).coins = c.coins ∧
    (execs (loadsUpTo j) ω c).cost ≤ c.cost + j * (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 50)
  | 0, _ => ⟨fun a ha => absurd ha (by omega), fun a _ => rfl, rfl, by simp [loadsUpTo]⟩
  | j + 1, hj => by
    obtain ⟨r1, r2, r3, r4⟩ := loads_exec ω K t Wv hK c hc hv j (by omega)
    set cj := execs (loadsUpTo j) ω c
    have hjj : cj.mem j = ((frameAddr K t j : ℕ) : ℤ) := by rw [r2 j le_rfl]; exact hc j (by omega)
    have hfa : ∀ a, cj.mem (frameAddr K t a) = c.mem (frameAddr K t a) := fun a =>
      r2 _ (by have := le_frameAddr K t a; omega)
    have hex : execs (loadsUpTo (j + 1)) ω c = exec (Instr.load j j) ω cj := by
      simp only [loadsUpTo, execs_append, execs_cons, execs_nil]; rfl
    have m' : (exec (Instr.load j j) ω cj).mem =
        Function.update cj.mem j (c.mem (frameAddr K t j)) := by
      simp only [exec, Config.write, hjj, Int.natAbs_natCast, hfa]
    have k' : (exec (Instr.load j j) ω cj).cost = cj.cost + (1 + adrLen j + adrLen j +
        wordLen ((frameAddr K t j : ℕ) : ℤ) + wordLen (c.mem (frameAddr K t j))) := by
      simp only [exec, Config.write, hjj, Int.natAbs_natCast, hfa]
    rw [hex]
    refine ⟨fun a ha => ?_, fun a ha => ?_, by rw [← r3]; rfl, ?_⟩
    · rw [m']
      by_cases haj : a = j
      · subst haj; rw [Function.update_self]
      · rw [Function.update_of_ne haj]; exact r1 a (by omega)
    · rw [m', Function.update_of_ne (by omega)]; exact r2 a (by omega)
    · rw [k']
      have w1 := wl_nat_mono (show frameAddr K t j ≤ frameAddr K t 9 by
        unfold frameAddr; nlinarith)
      have w2 := hv j (by omega)
      have := adr_small (k := j) (by omega)
      have e : (j + 1) * (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 50) =
        j * (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 50) +
          (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 50) := by ring
      rw [e]
      generalize cj.cost = y at *
      generalize wordLen ((frameAddr K t 9 : ℕ) : ℤ) = W at *
      generalize j * (W + Wv + 50) = z at *
      generalize wordLen ((frameAddr K t j : ℕ) : ℤ) = x1 at *
      generalize wordLen (c.mem (frameAddr K t j)) = x2 at *
      linarith

def epiSetup2 : List Instr := [Instr.const 2 11, Instr.mul 2 2 0, Instr.add 2 2 6, Instr.const 1 10,
  Instr.const 4 1]

theorem epiSetup2_exec (ω : ℕ → Bool) (c : Config) (K t : ℕ) (h0 : c.mem 0 = K)
    (h6 : c.mem 6 = t) :
    (execs epiSetup2 ω c).mem = Function.update (Function.update (Function.update c.mem 2
      ((frameAddr K t 10 : ℕ) : ℤ)) 1 10) 4 1 ∧
    (execs epiSetup2 ω c).coins = c.coins ∧
    (execs epiSetup2 ω c).cost ≤ c.cost + 8 * wordLen ((frameAddr K t 10 : ℕ) : ℤ) + 300 := by
  simp only [epiSetup2, execs_cons, execs_nil, exec, Config.write]
  simp (disch := decide) only [Function.update_self, Function.update_of_ne, Function.update_idem,
    h0, h6]
  have e : (11 : ℤ) * K + t = ((frameAddr K t 10 : ℕ) : ℤ) := by unfold frameAddr; push_cast; ring
  rw [e]
  refine ⟨rfl, trivial, ?_⟩
  have w1 := wl_nat_mono (show K ≤ frameAddr K t 10 by unfold frameAddr; nlinarith)
  have w2 := wl_nat_mono (show 11 * K ≤ frameAddr K t 10 by unfold frameAddr; nlinarith)
  have w3 := wl_nat_mono (show t ≤ frameAddr K t 10 by unfold frameAddr; nlinarith)
  have e2 : (11 : ℤ) * K = ((11 * K : ℕ) : ℤ) := by push_cast; ring
  rw [e2]
  have c11 : wordLen (11 : ℤ) = 5 := by decide
  have c10 : wordLen (10 : ℤ) = 5 := by decide
  have c1 : wordLen (1 : ℤ) = 2 := by decide
  rw [c11, c10, c1]
  have := adr_small (k := 0) (by omega)
  have := adr_small (k := 1) (by omega)
  have := adr_small (k := 2) (by omega)
  have := adr_small (k := 4) (by omega)
  have := adr_small (k := 6) (by omega)
  generalize wordLen ((frameAddr K t 10 : ℕ) : ℤ) = W at *
  generalize wordLen (K : ℤ) = x at *
  generalize wordLen ((11 * K : ℕ) : ℤ) = y at *
  generalize wordLen (t : ℤ) = z at *
  linarith

def epiCode (rE rT : ℕ) : Block :=
  (S1 (ldR 7 rE ++ ldR 6 rT ++ epiSetup2)).seq ((Block.forDown 7 4 (S1 epiBody)).seq
    (S1 (tailA1 ++ subsFrom 9 ++ loadsUpTo 10)))


theorem epiPre_exec (ω : ℕ → Bool) (c : Config) (K rE rT n t : ℕ) (hrE : rE < 100)
    (hrT : rT < 100) (h0 : c.mem 0 = K) (hK : 10 ≤ K) (hn : c.mem (frameAddr K 1 rE) = n)
    (ht : c.mem (frameAddr K 1 rT) = t) :
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 0 = K ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 6 = t ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 7 = n ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 1 = ((10 + 0 : ℕ) : ℤ) ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 4 = 1 ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem 2 = ((frameAddr K t (10 + 0) : ℕ) : ℤ) ∧
    (∀ a, K ≤ a → (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).mem a = c.mem a) ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).coins = c.coins ∧
    (execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c).cost ≤ c.cost + 3 * Pc K (wordLen (n : ℤ)) +
      3 * Pc K (wordLen (t : ℤ)) + 8 * wordLen ((frameAddr K t 10 : ℕ) : ℤ) + 300 := by
  rw [execs_append, execs_append]
  obtain ⟨m1, o1, k1⟩ := execs_ldR ω 7 rE hrE (by decide) (by decide) (by decide) c h0 hK
  set c1 := execs (ldR 7 rE) ω c
  have f1 : ∀ a, K ≤ a → c1.mem a = c.mem a := fun a ha => by
    rw [m1, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  have h0' : c1.mem 0 = K := by
    rw [m1]; simp (disch := decide) only [Function.update_of_ne]; exact h0
  obtain ⟨m2, o2, k2⟩ := execs_ldR ω 6 rT hrT (by decide) (by decide) (by decide) c1 h0' hK
  set c2 := execs (ldR 6 rT) ω c1
  have f2 : ∀ a, K ≤ a → c2.mem a = c.mem a := fun a ha => by
    rw [m2, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; exact f1 a ha
  have h0'' : c2.mem 0 = K := by
    rw [m2]; simp (disch := decide) only [Function.update_of_ne]; exact h0'
  have h6 : c2.mem 6 = t := by
    rw [m2, Function.update_self, f1 _ (le_frameAddr K 1 rT), ht]
  have h7 : c2.mem 7 = n := by
    rw [m2]; simp (disch := decide) only [Function.update_of_ne]
    rw [m1, Function.update_self, hn]
  obtain ⟨m3, o3, k3⟩ := epiSetup2_exec ω c2 K t h0'' h6
  rw [m3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [Function.update_of_ne]; exact h0''
  · simp (disch := decide) only [Function.update_of_ne]; exact h6
  · simp (disch := decide) only [Function.update_of_ne]; exact h7
  · rw [Function.update_of_ne (by decide), Function.update_self]; rfl
  · rw [Function.update_self]
  · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), Function.update_self]
  · intro a ha
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; exact f2 a ha
  · rw [o3, o2, o1]
  · have e1 : c.mem (frameAddr K 1 rE) = n := hn
    rw [e1] at k1
    have e2 : c1.mem (frameAddr K 1 rT) = t := by rw [f1 _ (le_frameAddr K 1 rT), ht]
    rw [e2] at k2
    generalize Pc K (wordLen (n : ℤ)) = x at *
    generalize Pc K (wordLen (t : ℤ)) = y at *
    generalize wordLen ((frameAddr K t 10 : ℕ) : ℤ) = z at *
    generalize c1.cost = a1 at *
    generalize c2.cost = a2 at *
    generalize (execs epiSetup2 ω c2).cost = a3 at *
    omega

theorem execs_tail_exec (ω : ℕ → Bool) (c : Config) (K t Wv : ℕ) (hK : 10 ≤ K)
    (h0 : c.mem 0 = K) (h6 : c.mem 6 = t)
    (hv : ∀ a, a < 10 → wordLen (c.mem (frameAddr K t a)) ≤ Wv) :
    (∀ a, a < 10 → (execs (tailA1 ++ subsFrom 9 ++ loadsUpTo 10) ω c).mem a =
      c.mem (frameAddr K t a)) ∧
    (∀ a, 10 ≤ a → a < K → (execs (tailA1 ++ subsFrom 9 ++ loadsUpTo 10) ω c).mem a = c.mem a) ∧
    (execs (tailA1 ++ subsFrom 9 ++ loadsUpTo 10) ω c).coins = c.coins ∧
    (execs (tailA1 ++ subsFrom 9 ++ loadsUpTo 10) ω c).cost ≤ c.cost +
      40 * (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 100) := by
  rw [execs_append, execs_append]
  obtain ⟨m1, o1, k1⟩ := tailA1_exec ω c K t h0 h6
  set c1 := execs tailA1 ω c
  obtain ⟨s1, s2, s3, s4⟩ := subs_exec ω K t hK 9 le_rfl c1
    (fun _ => by rw [m1, Function.update_of_ne (by decide)]; exact h0)
    (by rw [m1, Function.update_self])
  set c2 := execs (subsFrom 9) ω c1
  have fr : ∀ a, c2.mem (frameAddr K t a) = c.mem (frameAddr K t a) := fun a => by
    have := le_frameAddr K t a
    rw [s2 _ (by omega), m1, Function.update_of_ne (by omega)]
  obtain ⟨l1, l2, l3, l4⟩ := loads_exec ω K t Wv hK c2 (fun a ha => s1 a (by omega))
    (fun a ha => by rw [fr]; exact hv a ha) 10 le_rfl
  refine ⟨fun a ha => by rw [l1 a ha, fr], fun a ha haK => ?_, by rw [l3, s3, o1], ?_⟩
  · rw [l2 a ha, s2 a (by omega), m1, Function.update_of_ne (by omega)]
  · generalize wordLen ((frameAddr K t 9 : ℕ) : ℤ) = W at *
    generalize c1.cost = a1 at *
    generalize c2.cost = a2 at *
    generalize (execs (loadsUpTo 10) ω c2).cost = a3 at *
    nlinarith

theorem outputOf_eq_of (c : Config) (ℓ : ℕ) (f : ℕ → ℤ) (h0 : c.mem 0 = ℓ)
    (h : ∀ i < ℓ, c.mem (i + 1) = f i) : outputOf c = (List.range ℓ).map f := by
  unfold outputOf
  rw [h0, Int.toNat_natCast]
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem spec_epiCode (ω : ℕ → Bool) (K rE rT n t ℓ Wv : ℕ) (hrE : rE < 100) (hrT : rT < 100)
    (hK : 10 ≤ K) (htK : t < K) (hnK : 10 + n < K) (hℓ : ℓ ≤ n + 9) :
    Spec ω (epiCode rE rT)
      (fun c => c.mem 0 = K ∧ c.mem (frameAddr K 1 rE) = n ∧ c.mem (frameAddr K 1 rT) = t ∧
        c.mem (frameAddr K t 0) = ℓ ∧ ∀ i < n + 10, wordLen (c.mem (frameAddr K t i)) ≤ Wv)
      (fun c c' => outputOf c' = (List.range ℓ).map (fun i => c.mem (frameAddr K t (i + 1))) ∧
        c'.coins = c.coins ∧
        c'.cost ≤ c.cost + 3 * Pc K (wordLen (n : ℤ)) + 3 * Pc K (wordLen (t : ℤ)) +
          8 * wordLen ((frameAddr K t 10 : ℕ) : ℤ) + 300 +
          (n * (7 * wordLen (((n + 13) * K : ℕ) : ℤ) + 2 * Wv + 300 + forCost 7 4 n) +
            (adrLen 7 + 3)) + 40 * (wordLen ((frameAddr K t 9 : ℕ) : ℤ) + Wv + 100)) := by
  have hA := spec_straight ω (ldR 7 rE ++ ldR 6 rT ++ epiSetup2)
    (by simp [ldR, regAddr, epiSetup2, Instr.NonJump])
  have hB := spec_epiLoop ω K t n Wv htK hnK
  have hC := spec_straight ω (tailA1 ++ subsFrom 9 ++ loadsUpTo 10)
    (by simp [tailA1, subsFrom, loadsUpTo, Instr.NonJump])
  unfold epiCode
  refine Spec.of_forall fun c₀ _ hpre => ?_
  obtain ⟨h0, hn, ht, hl, hw⟩ := hpre
  obtain ⟨a0, a6, a7, a1, a4, a2, afr, aco, acost⟩ := epiPre_exec ω c₀ K rE rT n t hrE hrT h0 hK hn ht
  generalize hc1 : execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c₀ = c₁ at *
  have hBC := spec_seq hB hC (fun _ _ _ _ _ _ => trivial)
  have hA' := hA.conseq (pre' := fun c => c = c₀)
    (post' := fun c c' => c' = { execs (ldR 7 rE ++ ldR 6 rT ++ epiSetup2) ω c with pc := 0 } ∧
      c = c₀) (fun _ _ _ => trivial) (fun c c' _ _ hc h => ⟨h, hc⟩)
  have hall := spec_seq hA' hBC (by
    rintro c c' _ _ _ ⟨hc', hc⟩
    subst hc; rw [hc1] at hc'; subst hc'
    refine ⟨⟨a0, a6, a1, a4, a2, fun i hi => absurd hi (by omega), fun a _ => rfl⟩, a7, a4,
      fun i hi => ?_⟩
    show wordLen (c₁.mem _) ≤ Wv
    rw [afr _ (le_frameAddr K t _)]; exact hw _ (by omega))
  refine hall.conseq (fun c _ h => h) ?_
  rintro c c'' _ _ hc ⟨c', _, ⟨hc', -⟩, c2, _, ⟨⟨b0, b6, -, -, -, bcp, bfr⟩, bco, bcost⟩, rfl⟩
  subst hc; rw [hc1] at hc'; subst hc'
  have hfr2 : ∀ a, c2.mem (frameAddr K t a) = c.mem (frameAddr K t a) := fun a => by
    rw [bfr _ (le_frameAddr K t a)]; exact afr _ (le_frameAddr K t a)
  obtain ⟨t1, t2, t3, t4⟩ := execs_tail_exec ω c2 K t Wv hK b0 b6
    (fun a ha => by rw [hfr2]; exact hw a (by omega))
  refine ⟨?_, ?_, ?_⟩
  · apply outputOf_eq_of
    · rw [t1 0 (by decide), hfr2, hl]
    intro i hi
    by_cases h10 : i + 1 < 10
    · rw [t1 _ h10, hfr2]
    · rw [t2 _ (by omega) (by omega)]
      have e : i + 1 = 10 + (i - 9) := by omega
      rw [e, bcp _ (by omega)]
      rw [afr _ (le_frameAddr K t _)]
  · dsimp only
    rw [t3, bco, aco]
  · dsimp only
    refine le_trans t4 ?_
    clear t1 t2 t3 t4 bcp bfr hfr2
    generalize c2.cost = y at *
    generalize c₁.cost = x at *
    nlinarith



/-! ## Straight-line register micro-ops with functional semantics -/

inductive Op where
  | set (r : ℕ) (v : ℤ)
  | add (r a b : ℕ)
  | sub (r a b : ℕ)
  | mul (r a b : ℕ)
  | div (r a b : ℕ)
  | mod (r a b : ℕ)
  | rd (r x y : ℕ)
  | wr (x y s : ℕ)
  | phys (r x : ℕ)

def Op.code : Op → List Instr
  | .set r v => pSet r v
  | .add r a b => pAdd r a b
  | .sub r a b => pSub r a b
  | .mul r a b => pMul r a b
  | .div r a b => pDiv r a b
  | .mod r a b => pMod r a b
  | .rd r x y => pRd r x y
  | .wr x y s => pWr x y s
  | .phys r x => pPhys r x

def Op.regs : Op → Prop
  | .set r _ => r < 100
  | .add r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .sub r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .mul r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .div r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .mod r a b => r < 100 ∧ a < 100 ∧ b < 100
  | .rd r x y => r < 100 ∧ x < 100 ∧ y < 100
  | .wr x y s => x < 100 ∧ y < 100 ∧ s < 100
  | .phys r x => r < 100 ∧ x < 100

instance (o : Op) : Decidable o.regs := by cases o <;> unfold Op.regs <;> infer_instance

def Op.sem (low : ℕ → ℤ) : Op → St → St
  | .set r v, σ => vupd σ 1 r v
  | .add r a b, σ => vupd σ 1 r (σ 1 a + σ 1 b)
  | .sub r a b, σ => vupd σ 1 r (σ 1 a - σ 1 b)
  | .mul r a b, σ => vupd σ 1 r (σ 1 a * σ 1 b)
  | .div r a b, σ => vupd σ 1 r (σ 1 a / σ 1 b)
  | .mod r a b, σ => vupd σ 1 r (σ 1 a % σ 1 b)
  | .rd r x y, σ => vupd σ 1 r (σ (σ 1 x).toNat (σ 1 y).toNat)
  | .wr x y s, σ => vupd σ (σ 1 x).toNat (σ 1 y).toNat (σ 1 s)
  | .phys r x, σ => vupd σ 1 r (low (σ 1 x).toNat)

def Op.ok (K Wb : ℕ) (low : ℕ → ℤ) : Op → St → Prop
  | .set _ v, _ => wordLen v ≤ Wb
  | .add _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .sub _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .mul _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .div _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .mod _ a b, σ => wordLen (σ 1 a) ≤ Wb ∧ wordLen (σ 1 b) ≤ Wb
  | .rd _ x y, σ => 0 ≤ σ 1 x ∧ σ 1 x < K ∧ 0 ≤ σ 1 y ∧ wordLen (σ 1 x) ≤ Wb ∧
      wordLen (σ 1 y) ≤ Wb ∧ wordLen (σ (σ 1 x).toNat (σ 1 y).toNat) ≤ Wb
  | .wr x y s, σ => 0 ≤ σ 1 x ∧ σ 1 x < K ∧ 0 ≤ σ 1 y ∧ wordLen (σ 1 x) ≤ Wb ∧
      wordLen (σ 1 y) ≤ Wb ∧ wordLen (σ 1 s) ≤ Wb
  | .phys _ x, σ => 10 ≤ σ 1 x ∧ σ 1 x < K ∧ wordLen (σ 1 x) ≤ Wb ∧
      wordLen (low (σ 1 x).toNat) ≤ Wb

def opsB : List Op → Block
  | [] => Block.skip
  | o :: os => (S1 o.code).seq (opsB os)

def runOps (low : ℕ → ℤ) : List Op → St → St
  | [], σ => σ
  | o :: os, σ => runOps low os (o.sem low σ)

def okOps (K Wb : ℕ) (low : ℕ → ℤ) : List Op → St → Prop
  | [], _ => True
  | o :: os, σ => o.ok K Wb low σ ∧ okOps K Wb low os (o.sem low σ)

def Op.isReg : Op → Bool
  | .wr _ _ _ => false
  | _ => true

theorem runOps_append (low : ℕ → ℤ) (a b : List Op) (σ : St) :
    runOps low (a ++ b) σ = runOps low b (runOps low a σ) := by
  induction a generalizing σ with
  | nil => rfl
  | cons o os ih => exact ih _

theorem runOps_frame (low : ℕ → ℤ) (os : List Op) (h : ∀ o ∈ os, o.isReg = true) (σ : St)
    {t : ℕ} (ht : t ≠ 1) (i : ℕ) : runOps low os σ t i = σ t i := by
  induction os generalizing σ with
  | nil => rfl
  | cons o os ih =>
    simp only [runOps]
    rw [ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))]
    have ho := h o List.mem_cons_self
    cases o <;> simp_all [Op.isReg, Op.sem, vupd_ne_t _ _ _ _ _ _ ht]

section Ops
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem VT_op (Wb : ℕ) (o : Op) (ho : o.regs) :
    VT K low ω (S1 o.code) (o.ok K Wb low) (fun σ σ' => σ' = o.sem low σ) (fun _ => U K Wb) := by
  cases o with
  | set r v =>
    by_cases hv : wordLen v ≤ Wb
    · exact VT_set Wb r v ho hv |>.conseq (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
    · intro P b _ c _ ⟨_, hp⟩; exact absurd hp hv
  | add r a b => exact VT_add Wb r a b ho.1 ho.2.1 ho.2.2
  | sub r a b => exact VT_sub Wb r a b ho.1 ho.2.1 ho.2.2
  | mul r a b => exact VT_mul Wb r a b ho.1 ho.2.1 ho.2.2
  | div r a b => exact VT_div Wb r a b ho.1 ho.2.1 ho.2.2
  | mod r a b => exact VT_mod Wb r a b ho.1 ho.2.1 ho.2.2
  | rd r x y => exact VT_rd Wb r x y ho.1 ho.2.1 ho.2.2
  | wr x y s => exact VT_wr Wb x y s ho.1 ho.2.1 ho.2.2
  | phys r x =>
    refine (VT_pPhys r x ho.1 ho.2).conseq (fun _ ⟨a, b, _⟩ => ⟨a, b⟩) (fun _ _ _ h => h) ?_
    rintro σ ⟨_, _, h1, h2⟩
    exact_mod_cast Pc_le_U (K := K) (by omega) 7 (by norm_num)

theorem VT_ops (Wb : ℕ) : ∀ os : List Op, (∀ o ∈ os, o.regs) →
    VT K low ω (opsB os) (okOps K Wb low os) (fun σ σ' => σ' = runOps low os σ)
      (fun _ => os.length * U K Wb)
  | [], _ => VT_skip.conseq (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => by simp)
  | o :: os, h => by
    have h1 := (VT_op (K := K) (low := low) (ω := ω) Wb o (h o List.mem_cons_self)).conseq
      (P' := okOps K Wb low (o :: os)) (fun σ hp => hp.1) (fun _ _ _ h => h) (fun _ _ => le_rfl)
    have h2 := VT_ops Wb os (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))
    refine (VT_seq h1 h2 (fun σ σ' hp e => e ▸ hp.2) (fun _ => ((os.length + 1 : ℕ) : ℝ) * U K Wb)
      ?_).conseq (fun σ hp => hp) ?_ ?_
    · intro σ σ' _ _; push_cast; linarith
    · rintro σ σ'' _ ⟨σ', e1, e2⟩; rw [e2, e1]; rfl
    · intro σ _; simp only [List.length_cons]; exact le_rfl


theorem wl_le {x : ℤ} {V Wb : ℕ} (h : x.natAbs ≤ V) (hV : wordLen (V : ℤ) ≤ Wb) : wordLen x ≤ Wb :=
  le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; exact h)) hV

/-! ### Copy `low (off + i)` into frame `td` (register 12) for `a ≤ i < a + n` -/

def pcopyBody (rOff : ℕ) : Block := opsB [.add 24 rOff 21, .phys 23 24, .wr 12 21 23]

def pcopy (rOff : ℕ) : Block := vFor 21 22 11 (pcopyBody rOff)

theorem VT_pcopy (rOff : ℕ) (hr : rOff < 100) (h21 : rOff ≠ 21) (h22 : rOff ≠ 22)
    (h23 : rOff ≠ 23) (h24 : rOff ≠ 24) (td off a n V Wb : ℕ) (htd : 1 < td) (htdK : td < K)
    (hrng : ∀ i, a ≤ i → i < a + n → 10 ≤ off + i ∧ off + i < K ∧ (low (off + i)).natAbs ≤ V)
    (hV1 : off + a + n ≤ V) (hV2 : td ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) :
    VT K low ω (pcopy rOff)
      (fun σ => σ 1 12 = td ∧ σ 1 rOff = off ∧ σ 1 21 = a ∧ σ 1 22 = n ∧ σ 1 11 = 1)
      (fun σ σ' => (∀ i, a ≤ i → i < a + n → σ' td i = low (off + i)) ∧
        (∀ t i, t ≠ 1 → ¬ (t = td ∧ a ≤ i ∧ i < a + n) → σ' t i = σ t i) ∧
        RAgr σ σ' [21, 22, 23, 24] ∧ σ' 1 21 = a + n ∧ σ' 1 22 = 0)
      (fun _ => n * (3 * U K Wb + oFor K Wb) + 2 * oFor K Wb) := by
  have hU := U_nonneg (K := K) Wb
  let I : St → ℕ → St → Prop := fun σ₀ k σ =>
    σ₀ 1 12 = td ∧ σ₀ 1 rOff = off ∧ σ₀ 1 21 = a ∧ σ₀ 1 22 = n ∧
    (∀ i, a ≤ i → i < a + k → σ td i = low (off + i)) ∧
    (∀ t i, t ≠ 1 → ¬ (t = td ∧ a ≤ i ∧ i < a + k) → σ t i = σ₀ t i) ∧
    RAgr σ₀ σ [21, 22, 23, 24]
  have hfor := VT_for (K := K) (low := low) (ω := ω) (rt := 21) (rr := 22) (r1 := 11)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (B := pcopyBody rOff) n Wb I (3 * U K Wb) (by linarith) ?hI ?hB
  · refine hfor.conseq ?_ ?_ ?_
    · rintro σ ⟨e1, e2, e3, e4, e5⟩
      refine ⟨⟨e1, e2, e3, e4, fun i h1 h2 => by omega, fun _ _ _ _ => rfl, RAgr.refl _ _⟩,
        e4, e5, by rw [e3]; positivity, ?_, ?_⟩
      · rw [e3]; exact wl_le (by omega) hVW
      · exact wl_le (by simp; omega) hVW
    · rintro σ σ' ⟨e1, e2, e3, e4, e5⟩ ⟨⟨_, _, _, _, hcp, hfr, hag⟩, hrr, hrt, _⟩
      exact ⟨hcp, hfr, hag, by rw [hrt, e3], hrr⟩
    · intro _ _; exact le_rfl
  case hI =>
    rintro σ₀ k σ v w ⟨e1, e2, e3, e4, hcp, hfr, hag⟩
    refine ⟨e1, e2, e3, e4, fun i h1 h2 => ?_, fun t i ht hn => ?_, fun x hx => ?_⟩
    · rw [vupd_ne_t _ _ _ _ _ _ (by omega), vupd_ne_t _ _ _ _ _ _ (by omega)]; exact hcp i h1 h2
    · rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]; exact hfr t i ht hn
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [vupd_reg_ne _ _ _ _ hx.2.1, vupd_reg_ne _ _ _ _ hx.1]; exact hag x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2])
  case hB =>
    intro σ₀ k hk
    have hops := VT_ops (K := K) (low := low) (ω := ω) Wb [.add 24 rOff 21, .phys 23 24, .wr 12 21 23]
      (by simp [Op.regs]; omega)
    refine hops.conseq (P' := fun σ => I σ₀ k σ ∧ σ 1 22 = ((n - k : ℕ) : ℤ) ∧
        σ 1 21 = σ₀ 1 21 + k ∧ σ 1 11 = 1) ?_ ?_ (fun _ _ => by norm_num)
    · rintro σ ⟨⟨e1, e2, e3, e4, hcp, hfr, hag⟩, hrr, hrc, hr1⟩
      have r12 : σ 1 12 = td := by rw [hag 12 (by simp)]; exact e1
      have rOf : σ 1 rOff = off := by rw [hag rOff (by simp [h21, h22, h23, h24])]; exact e2
      have r21 : σ 1 21 = ((a + k : ℕ) : ℤ) := by rw [hrc, e3]; push_cast; ring
      obtain ⟨g1, g2, g3⟩ := hrng (a + k) (by omega) (by omega)
      simp only [okOps, Op.ok, Op.sem, vupd_apply, rOf, r21, r12]
      simp only [true_and, show ¬ ((24 : ℕ) = 23) by decide, show ¬ ((12 : ℕ) = 23) by decide,
        show ¬ ((12 : ℕ) = 24) by decide, show ¬ ((21 : ℕ) = 23) by decide,
        show ¬ ((21 : ℕ) = 24) by decide, if_false, if_true, and_true, and_self]
      have e : ((off : ℤ) + ((a + k : ℕ) : ℤ)).toNat = off + (a + k) := by omega
      rw [e]
      refine ⟨⟨wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW⟩,
        ⟨by omega, by omega, wl_le (by omega) hVW, wl_le g3 hVW⟩, by omega, by omega, by omega,
        wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW, wl_le g3 hVW⟩
    · rintro σ σ' ⟨⟨e1, e2, e3, e4, hcp, hfr, hag⟩, hrr, hrc, hr1⟩ rfl
      have r12 : σ 1 12 = td := by rw [hag 12 (by simp)]; exact e1
      have rOf : σ 1 rOff = off := by rw [hag rOff (by simp [h21, h22, h23, h24])]; exact e2
      have r21 : σ 1 21 = ((a + k : ℕ) : ℤ) := by rw [hrc, e3]; push_cast; ring
      have e : ((off : ℤ) + ((a + k : ℕ) : ℤ)).toNat = off + (a + k) := by omega
      have hform : runOps low [.add 24 rOff 21, .phys 23 24, .wr 12 21 23] σ =
          vupd (vupd (vupd σ 1 24 ((off : ℤ) + ((a + k : ℕ) : ℤ))) 1 23 (low (off + (a + k))))
            td (a + k) (low (off + (a + k))) := by
        simp only [runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 23 by decide),
          vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 24 by decide),
          vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 23 by decide),
          vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 24 by decide),
          vupd_reg_ne _ _ _ _ (show (24 : ℕ) ≠ 23 by decide), vupd_same, rOf, r21, r12, e,
          Int.toNat_natCast]
      rw [hform]
      have h1td : (1 : ℕ) ≠ td := by omega
      refine ⟨⟨e1, e2, e3, e4, fun i h1 h2 => ?_, fun t i ht hn => ?_, fun x hx => ?_⟩,
        ?_, ?_, ?_⟩
      · rw [vupd_apply]
        split_ifs with h
        · rw [h.2]
        · rw [vupd_ne_t _ _ _ _ _ _ h1td.symm, vupd_ne_t _ _ _ _ _ _ h1td.symm]
          exact hcp i h1 (by omega)
      · rw [vupd_apply]
        split_ifs with h
        · exact absurd ⟨h.1, by omega, by omega⟩ hn
        · rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]
          exact hfr t i ht (fun ⟨h1, h2, h3⟩ => hn ⟨h1, h2, by omega⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ hx.2.2.1, vupd_reg_ne _ _ _ _ hx.2.2.2]
        exact hag x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2])
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ (by decide),
          vupd_reg_ne _ _ _ _ (by decide)]
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ (by decide),
          vupd_reg_ne _ _ _ _ (by decide)]
      · rw [vupd_ne_t _ _ _ _ _ _ h1td, vupd_reg_ne _ _ _ _ (by decide),
          vupd_reg_ne _ _ _ _ (by decide)]; exact hr1

end Ops



/-! ## The main VM program: constant registers -/

def kregList : List ℕ := [10, 11, 12, 13, 14, 45, 46, 43, 51, 15, 48, 49, 41, 44]

def Kregs (L : ℕ) (σ : St) : Prop :=
  σ 1 10 = L ∧ σ 1 11 = 1 ∧ σ 1 12 = 2 ∧ σ 1 13 = 3 ∧ σ 1 14 = 4 ∧ σ 1 45 = 5 ∧ σ 1 46 = 6 ∧
  σ 1 43 = 7 ∧ σ 1 51 = 9 ∧ σ 1 15 = 8 * (L : ℤ) - 1 ∧ σ 1 48 = (L : ℤ) + 1 ∧
  σ 1 49 = (L : ℤ) + 2 ∧ σ 1 41 = (L : ℤ) + 3 ∧ σ 1 44 = 0

theorem Kregs.agr {L : ℕ} {σ σ' : St} {E : List ℕ} (h : Kregs L σ) (hA : RAgr σ σ' E)
    (hE : ∀ r ∈ kregList, r ∉ E) : Kregs L σ' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14⟩ := h
  have g : ∀ r ∈ kregList, σ' 1 r = σ 1 r := fun r hr => hA r (hE r hr)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [g _ (by simp [kregList])]; assumption)

theorem Kregs.upd {L : ℕ} {σ : St} (h : Kregs L σ) {r : ℕ} (hr : r ∉ kregList) (v : ℤ) :
    Kregs L (vupd σ 1 r v) :=
  h.agr (E := [r]) (fun x hx => by rw [vupd_reg_ne]; simpa using hx)
    (fun x hx h' => by simp at h'; subst h'; exact hr hx)

theorem Kregs.updF {L : ℕ} {σ : St} (h : Kregs L σ) {t : ℕ} (ht : t ≠ 1) (i : ℕ) (v : ℤ) :
    Kregs L (vupd σ t i v) :=
  h.agr (E := []) (fun x _ => vupd_ne_t _ _ _ _ _ _ (Ne.symm ht)) (fun _ _ h' => by simp at h')

theorem Kregs.reg {L : ℕ} {σ : St} (h : Kregs L σ) :
    σ 1 10 = L ∧ σ 1 11 = 1 ∧ σ 1 12 = 2 ∧ σ 1 13 = 3 ∧ σ 1 14 = 4 ∧ σ 1 45 = 5 ∧ σ 1 46 = 6 ∧
    σ 1 43 = 7 ∧ σ 1 51 = 9 ∧ σ 1 15 = 8 * (L : ℤ) - 1 ∧ σ 1 48 = (L : ℤ) + 1 ∧
    σ 1 49 = (L : ℤ) + 2 ∧ σ 1 41 = (L : ℤ) + 3 ∧ σ 1 44 = 0 := h

/-! ## Phase 0: constants -/

def setupR : List Op := [.set 11 1, .set 12 2, .set 13 3, .set 14 4, .set 45 5, .set 46 6,
  .set 43 7, .set 51 9, .set 40 8, .mul 15 40 10, .sub 15 15 11, .add 48 10 11, .add 49 48 11,
  .add 41 49 11]

def setupOps : List Op := setupR ++ [.wr 45 44 11, .wr 12 44 10]

section Phases
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem VT_setup (L V Wb : ℕ) (hL : 2 ≤ L) (hK : 100 ≤ K) (hV : 8 * L + 8 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VT K low ω (opsB setupOps)
      (fun σ => σ 1 10 = L ∧ σ 1 44 = 0 ∧ ∀ t, t ≠ 1 → ∀ i, σ t i = 0)
      (fun _ σ' => Kregs L σ' ∧ σ' 2 0 = L ∧ σ' 5 0 = 1 ∧
        ∀ t i, t ≠ 1 → ¬ (t = 2 ∧ i = 0) → ¬ (t = 5 ∧ i = 0) → σ' t i = 0)
      (fun _ => 16 * U K Wb) := by
  refine (VT_ops (K := K) (low := low) (ω := ω) Wb setupOps (by decide)).conseq ?_ ?_
    (fun _ _ => by norm_num [setupOps, setupR])
  · rintro σ ⟨h10, h44, _⟩
    simp only [setupOps, setupR, List.cons_append, List.nil_append, okOps, Op.sem, Op.ok, vupd_apply]
    norm_num [h10, h44]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [and_assoc]) <;> (try refine ⟨?_, ?_⟩) <;> (try refine ⟨?_, ?_⟩) <;>
      (try refine ⟨?_, ?_⟩) <;>
      first | omega | exact wl_le (by simp; omega) hVW | exact wl_le (by omega) hVW
  · rintro σ σ' ⟨h10, h44, h0⟩ rfl
    rw [setupOps, runOps_append]
    have hY : Kregs L (runOps low setupR σ) := by
      simp only [Kregs, setupR, runOps, Op.sem, vupd_apply]
      norm_num [h10, h44]
      constructor <;> ring
    have hF : ∀ t i, t ≠ 1 → runOps low setupR σ t i = 0 := fun t i ht => by
      rw [runOps_frame low setupR (by decide) σ ht i]; exact h0 t ht i
    obtain ⟨y10, y11, y12, -, -, y45, -, -, -, -, -, -, -, y44⟩ := hY.reg
    generalize runOps low setupR σ = Y at hY hF y10 y11 y12 y45 y44
    have e : runOps low [.wr 45 44 11, .wr 12 44 10] Y = vupd (vupd Y 5 0 1) 2 0 L := by
      simp only [runOps, Op.sem, vupd_ne_t _ _ _ _ _ _ (show (1 : ℕ) ≠ 5 by decide), y10, y11,
        y12, y45, y44, Int.reduceToNat]
    rw [e]
    refine ⟨(hY.updF (by decide) _ _).updF (by decide) _ _, by simp [vupd_apply],
      by simp [vupd_apply], fun t i ht h2 h5 => ?_⟩
    rw [vupd_apply, vupd_apply, if_neg h2, if_neg h5]; exact hF t i ht


/-! ## Phase 1: the input into frame 2 -/

def inA : List Op := [.set 21 1, .set 22 9]
def inB : List Op := [.add 22 10 44]
def P_in : Block := (((opsB inA).seq (pcopy 15)).seq (opsB inB)).seq (pcopy 44)

theorem VT_in (inp : List ℤ) (V Wb : ℕ) (hL : 2 ≤ inp.length) (hK : 8 * inp.length + 20 ≤ K)
    (hlowA : ∀ k, 1 ≤ k → k ≤ 9 → low (8 * inp.length - 1 + k) = initMem inp k)
    (hlowB : ∀ k, 10 ≤ k → k < 10 + inp.length → low k = initMem inp k)
    (hinp : ∀ k, (initMem inp k).natAbs ≤ V)
    (hV : 8 * inp.length + 20 ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb) (hW : 10 ≤ Wb) :
    VT K low ω P_in
      (fun σ => Kregs inp.length σ ∧ σ 2 0 = inp.length ∧ ∀ i, i ≠ 0 → σ 2 i = 0)
      (fun σ σ' => Kregs inp.length σ' ∧ (∀ i, σ' 2 i = initMem inp i) ∧
        ∀ t i, t ≠ 1 → t ≠ 2 → σ' t i = σ t i)
      (fun _ => (inp.length + 9) * (3 * U K Wb + oFor K Wb) + 4 * oFor K Wb + 3 * U K Wb) := by
  set L := inp.length with hLdef
  have hU := U_nonneg (K := K) Wb
  have hoF : 0 ≤ oFor K Wb := by unfold oFor; positivity
  -- step a
  have ha := (VT_ops (K := K) (low := low) (ω := ω) Wb inA (by decide)).strengthen
    (fun σ => Kregs L σ ∧ σ 2 0 = L ∧ ∀ i, i ≠ 0 → σ 2 i = 0) (fun σ _ => by
      simp only [inA, okOps, Op.ok]; refine ⟨wl_le (by simp; omega) hVW, wl_le (by simp; omega) hVW, trivial⟩)
  -- step p15
  have hp1 := (VT_pcopy (K := K) (low := low) (ω := ω) 15 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 2 (8 * L - 1) 1 9 V Wb (by norm_num) (by omega)
    (fun i h1 h2 => ⟨by omega, by omega, by rw [hlowA i h1 (by omega)]; exact hinp i⟩)
    (by omega) (by omega) hVW)
  have hs1 := VT_seq ha hp1 (fun σ σ' hP e => by
    rw [e.2]; obtain ⟨hk, _⟩ := hP
    simp only [inA, runOps, Op.sem]
    obtain ⟨k10, k11, k12, -, -, -, -, -, -, k15, -⟩ := hk
    simp only [vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 21 by decide),
      vupd_reg_ne _ _ _ _ (show (15 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (15 : ℕ) ≠ 21 by decide),
      vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 21 by decide), vupd_same, k12, k11, k15]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | (push_cast; omega) | norm_num)
    (fun _ => 2 * U K Wb + (9 * (3 * U K Wb + oFor K Wb) + 2 * oFor K Wb))
    (fun _ _ _ _ => by simp only [inA, List.length_cons, List.length_nil]; push_cast; linarith)
  have hs1' := hs1.conseq (fun σ h => h) (Q' := fun σ σ' => Kregs L σ' ∧ σ' 1 21 = 10 ∧
      (∀ i, 1 ≤ i → i < 10 → σ' 2 i = initMem inp i) ∧ σ' 2 0 = L ∧
      (∀ i, 10 ≤ i → σ' 2 i = 0) ∧
      (∀ t i, t ≠ 1 → t ≠ 2 → σ' t i = σ t i)) (by
    rintro σ σ'' hP ⟨σ', ⟨-, e⟩, hcp, hfr, hag, h21, -⟩
    subst e
    obtain ⟨hk, h20, h2z⟩ := hP
    have hk' : Kregs L (runOps low inA σ) := (hk.upd (by decide) _).upd (by decide) _
    refine ⟨hk'.agr hag (by decide), by rw [h21]; norm_num, fun i h1 h2 => ?_, ?_, fun i hi => ?_,
      fun t i ht ht2 => ?_⟩
    · rw [hcp i h1 (by omega), ← hlowA i h1 (by omega)]
    · rw [hfr 2 0 (by decide) (by omega)]
      rw [runOps_frame low inA (by decide) σ (by decide)]; exact h20
    · rw [hfr 2 i (by decide) (by omega), runOps_frame low inA (by decide) σ (by decide)]
      exact h2z i (by omega)
    · rw [hfr t i ht (by omega), runOps_frame low inA (by decide) σ ht])
    (fun _ _ => le_rfl)
  -- step b
  have hb := (VT_ops (K := K) (low := low) (ω := ω) Wb inB (by decide))
  have hs2 := VT_seq hs1' hb (fun σ σ' _ h => by
    obtain ⟨⟨k10, -, -, -, -, -, -, -, -, -, -, -, -, k44⟩, -⟩ := h
    simp only [inB, okOps, Op.ok, k10, k44]
    exact ⟨⟨wl_le (by simp; omega) hVW, wl_le (by simp) hVW⟩, trivial⟩)
    (fun _ => 2 * U K Wb + (9 * (3 * U K Wb + oFor K Wb) + 2 * oFor K Wb) + U K Wb)
    (fun _ _ _ _ => by simp only [inB, List.length_cons, List.length_nil]; push_cast; linarith)
  -- step p44
  have hp2 := (VT_pcopy (K := K) (low := low) (ω := ω) 44 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 2 0 10 L V Wb (by norm_num) (by omega)
    (fun i h1 h2 => ⟨by omega, by omega, by rw [Nat.zero_add, hlowB i h1 (by omega)]; exact hinp i⟩)
    (by omega) (by omega) hVW)
  have hs3 := VT_seq hs2 hp2 (fun σ σ'' _ h => by
    obtain ⟨σ', ⟨hk, h21, -⟩, e⟩ := h
    subst e
    obtain ⟨k10, k11, k12, -, -, -, -, -, -, -, -, -, -, k44⟩ := hk
    simp only [inB, runOps, Op.sem, vupd_reg_ne _ _ _ _ (show (12 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (44 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (21 : ℕ) ≠ 22 by decide),
      vupd_reg_ne _ _ _ _ (show (11 : ℕ) ≠ 22 by decide), vupd_same, k10, k11, k12, k44, h21]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> first | rfl | trivial | (push_cast; omega) | norm_num)
    (fun _ => (L + 9) * (3 * U K Wb + oFor K Wb) + 4 * oFor K Wb + 3 * U K Wb)
    (fun _ _ _ _ => by push_cast; nlinarith)
  refine hs3.conseq (fun σ h => h) ?_ (fun _ _ => le_rfl)
  rintro σ σ''' hP ⟨σ'', ⟨σ', ⟨hk, h21, hA, h20, hB, hfr⟩, e⟩, hcp, hfr2, hag, -, -⟩
  subst e
  have hk' : Kregs L (runOps low inB σ') := hk.upd (by decide) _
  refine ⟨hk'.agr hag (by decide), fun i => ?_, fun t i ht ht2 => ?_⟩
  · rcases Nat.lt_or_ge i 10 with hi | hi
    · rw [hfr2 2 i (by decide) (by omega), runOps_frame low inB (by decide) σ' (by decide)]
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0; rw [h20]; rfl
      · exact hA i h0 hi
    · rcases Nat.lt_or_ge i (10 + L) with hi2 | hi2
      · rw [hcp i hi (by omega), Nat.zero_add, hlowB i hi hi2]
      · rw [hfr2 2 i (by decide) (by omega), runOps_frame low inB (by decide) σ' (by decide),
          hB i hi]
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        show (0 : ℤ) = inp.getD j 0
        rw [List.getD_eq_default _ _ (by omega)]
  · rw [hfr2 t i ht (by omega), runOps_frame low inB (by decide) σ' ht, hfr t i ht ht2]


end Phases

end VM
end SubsetSumPartialMatch.SubsetSum


