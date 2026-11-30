-- Prove2me | Definitions.hex_fd.hex_f5.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_B
-- name    : SubsetSumPartialMatch_SubsetSum_TOPLib_B
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:24:23.035842+00:00
-- url     : https://prove2.me/theorems/fdf50510-3567-446c-baed-79e72915b30a
-- title:
--   VM triples seeing coins; copy, random-bit and bit-decoding loops; prologue
-- statement:
--   Library part B for the composition of Theorem 2.2.
--
--   It contains:
--
--   1. Triples that track the coin counter (`VTc`).
--   2. A frame-copy loop.
--   3. A loop that reads $N$ random tape bits into a frame.
--   4. A loop that decodes a block of bits (least significant first) into a number.
--   5. The raw prologue, which saves the input and sets the frame size $K=(L+16)^3$ for input length $L$.
--
--   **Formalization Note** All statements are proved.
-- source:
--   Infrastructure for the proof of Theorem 2.2 (pp. 10-15) of the mission source paper; RAM model of Def_SubsetSumPartialMatch_SubsetSum_RAM

import Mathlib
import Definitions.hex_73.hex_c9.Def_SubsetSumPartialMatch_SubsetSum_TOPLib_A


namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

/-! ## Triples that see the coin counter -/

abbrev Sk := St × ℕ

def VS (K : ℕ) (c : Config) : Sk := (Vm K c.mem, c.coins)

@[simp] theorem VS_tick (K : ℕ) (c : Config) (k : ℕ) : VS K (c.tick k) = VS K c := rfl
@[simp] theorem VS_pc (K : ℕ) (c : Config) (p : ℕ) : VS K { c with pc := p } = VS K c := rfl

def VTc (K : ℕ) (low : ℕ → ℤ) (ω : ℕ → Bool) (B : Block) (P : Sk → Prop) (Q : Sk → Sk → Prop)
    (C : Sk → ℝ) : Prop :=
  Spec ω B (fun c => CtxM K low c.mem ∧ P (VS K c))
    (fun c c' => CtxM K low c'.mem ∧ Q (VS K c) (VS K c') ∧
      (c'.cost : ℝ) ≤ c.cost + C (VS K c))

section VTc
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem VTc.conseq {B : Block} {P P' : Sk → Prop} {Q Q' : Sk → Sk → Prop} {C C' : Sk → ℝ}
    (h : VTc K low ω B P Q C) (hP : ∀ s, P' s → P s) (hQ : ∀ s s', P' s → Q s s' → Q' s s')
    (hC : ∀ s, P' s → C s ≤ C' s) : VTc K low ω B P' Q' C' := by
  refine Spec.conseq h (fun c _ ⟨h1, h2⟩ => ⟨h1, hP _ h2⟩) ?_
  rintro c c' _ _ ⟨_, hp⟩ ⟨h1, h2, h3⟩
  exact ⟨h1, hQ _ _ hp h2, h3.trans (by linarith [hC _ hp])⟩

theorem VTc_of_VT {B : Block} {P : St → Prop} {Q : St → St → Prop} {C : St → ℝ}
    (h : VT K low ω B P Q C) :
    VTc K low ω B (fun s => P s.1) (fun s s' => Q s.1 s'.1 ∧ s'.2 = s.2) (fun s => C s.1) := by
  refine Spec.conseq h (fun c _ h => h) ?_
  rintro c c' _ _ _ ⟨h1, h2, h3, h4⟩
  exact ⟨h1, ⟨h2, h4⟩, h3⟩

theorem VTc_seq {B₁ B₂ : Block} {P₁ P₂ : Sk → Prop} {Q₁ Q₂ : Sk → Sk → Prop} {C₁ C₂ : Sk → ℝ}
    (h₁ : VTc K low ω B₁ P₁ Q₁ C₁) (h₂ : VTc K low ω B₂ P₂ Q₂ C₂)
    (hmid : ∀ s s', P₁ s → Q₁ s s' → P₂ s') (C : Sk → ℝ)
    (hC : ∀ s s', P₁ s → Q₁ s s' → C₁ s + C₂ s' ≤ C s) :
    VTc K low ω (B₁.seq B₂) P₁ (fun s s'' => ∃ s', Q₁ s s' ∧ Q₂ s' s'') C := by
  refine Spec.conseq (spec_seq h₁ h₂ (fun c c' _ _ ⟨_, hp⟩ ⟨h1, h2, _⟩ => ⟨h1, hmid _ _ hp h2⟩))
    (fun _ _ h => h) ?_
  rintro c c'' _ _ ⟨_, hp⟩ ⟨c', _, ⟨_, q1, k1⟩, ⟨h2, q2, k2⟩⟩
  exact ⟨h2, ⟨_, q1, q2⟩, by linarith [hC _ _ hp q1]⟩

/-- `R r := ` the next coin. -/
def pRand (r : ℕ) : List Instr := [Instr.rand 2] ++ stR r 2

theorem VTc_rand (r : ℕ) (hr : r < 100) :
    VTc K low ω (Block.straight (pRand r)) (fun _ => True)
      (fun s s' => s' = (vupd s.1 1 r (if ω s.2 then 1 else 0), s.2 + 1))
      (fun _ => 4 * Pc K 2) := by
  refine Spec.conseq (spec_straight ω (pRand r) (by simp [pRand, stR, regAddr, Instr.NonJump]))
    (fun _ _ _ => trivial) ?_
  rintro c c' _ _ ⟨hc, _⟩ rfl
  have h0 := hc.1
  have hK := hc.2.1
  rw [pRand, execs_append]
  simp only [execs_cons, execs_nil]
  set c1 := exec (Instr.rand 2) ω c
  set v : ℤ := if ω c.coins then 1 else 0
  have e1 : c1.mem = Function.update c.mem 2 v := rfl
  have e1c : c1.cost = c.cost + (2 + adrLen 2) := rfl
  have e1o : c1.coins = c.coins + 1 := rfl
  have hc1 : CtxM K low c1.mem := by rw [e1]; exact CtxM_update_scr v hc (by norm_num) (by norm_num)
  obtain ⟨m2, o2, k2⟩ := execs_stR ω r 2 hr (by norm_num) (by norm_num) (by norm_num) c1
    hc1.1 (by omega)
  have hv : c1.mem 2 = v := by rw [e1]; simp
  have hwv : wordLen v ≤ 2 := by
    simp only [v]; split_ifs <;> simp [wordLen_one, wordLen_zero]
  refine ⟨?_, ?_, ?_⟩
  · show CtxM K low (execs (stR r 2) ω c1).mem
    rw [m2]
    exact CtxM_update_frame _ _ (CtxM_update_scr _ (CtxM_update_scr _ hc1 (by norm_num)
      (by norm_num)) (by norm_num) (by norm_num))
  · show (Vm K (execs (stR r 2) ω c1).mem, (execs (stR r 2) ω c1).coins) = _
    rw [m2, o2, e1o, Vm_update_frame _ _ _ (by omega), Vm_update_low _ _ (by omega),
      Vm_update_low _ _ (by omega), hv, e1, Vm_update_low _ _ (by omega)]
    rfl
  · show ((execs (stR r 2) ω c1).cost : ℝ) ≤ c.cost + 4 * Pc K 2
    rw [hv] at k2
    have a2 := adrLen_le_self 2
    have hP : Pc K (wordLen v) ≤ Pc K 2 := Pc_mono hwv
    have := sq_ge_lin (wordLen (K : ℤ) + 2)
    have : (c1.cost : ℝ) ≤ c.cost + Pc K 2 := by
      rw [e1c]; push_cast; unfold Pc; exact_mod_cast (by omega)
    have : ((execs (stR r 2) ω c1).cost : ℝ) ≤ c1.cost + 3 * Pc K 2 := by
      exact_mod_cast (by omega : (execs (stR r 2) ω c1).cost ≤ c1.cost + 3 * Pc K 2)
    linarith

theorem VTc_while {r : ℕ} (hr : r < 100) {B : Block} (I : Sk → Sk → Prop) (μ : Sk → Sk → ℕ)
    (Φ : Sk → Sk → ℝ) (CB : Sk → Sk → ℝ)
    (hB : ∀ s₀, VTc K low ω B (fun s => I s₀ s ∧ 0 < s.1 1 r)
      (fun s s' => I s₀ s' ∧ μ s₀ s' < μ s₀ s ∧
        CB s₀ s + ovh K r s.1 + ovh K r s'.1 + Φ s₀ s' ≤ Φ s₀ s) (CB s₀))
    (hfin : ∀ s₀ s, I s₀ s → s.1 1 r ≤ 0 → ovh K r s.1 ≤ Φ s₀ s) :
    VTc K low ω (vWhile r B) (fun s => I s s) (fun s₀ s => I s₀ s ∧ s.1 1 r ≤ 0)
      (fun s₀ => ovh K r s₀.1 + Φ s₀ s₀) := by
  have hpc : ∀ x : Config, ({ x with pc := 0 } : Config).mem = x.mem := fun _ => rfl
  let Inv : Config → Config → Prop := fun c₀ c =>
    CtxM K low c.mem ∧ c.mem 9 = Vm K c.mem 1 r ∧ I (VS K c₀) (VS K c) ∧
      (c.cost : ℝ) + Φ (VS K c₀) (VS K c) ≤ c₀.cost + Φ (VS K c₀) (VS K c₀)
  have hw := spec_while (ω := ω) (r := 9) (B := B.seq (Block.straight (ldR 9 r)))
    (fun c => CtxM K low c.mem ∧ c.mem 9 = Vm K c.mem 1 r ∧ I (VS K c) (VS K c))
    Inv (fun c₀ c => μ (VS K c₀) (VS K c))
    (fun c _ ⟨a, b, d⟩ => ⟨a, b, d, le_refl _⟩) ?body
  case body =>
    intro c₀ c _ ⟨hc, h9, hI, hcost⟩ hpos
    have hs := spec_seq (hB (VS K c₀)) (spec_straight_pre (ldR 9 r) (nonJump_ldR 9 r)
      (fun c' => CtxM K low c'.mem)) (fun _ _ _ _ _ ⟨h, _⟩ => h)
    refine (hs.conseq (pre' := fun c₁ => c₁ = c.tick (testCost 9 c)) ?_ ?_)
    · rintro c₁ _ rfl
      exact ⟨hc, hI, by show 0 < Vm K c.mem 1 r; rw [← h9]; exact hpos⟩
    · rintro c₁ c₂ _ _ rfl ⟨c', _, ⟨hc', ⟨hI', hμ, hΦ⟩, hk⟩, he, _⟩
      obtain ⟨a, b, d, k⟩ := execs_test r hr c' hc'
      have tc := testCost_le (K := K) c
      rw [h9] at tc
      have hm2 : c₂.mem = (execs (ldR 9 r) ω c').mem := by rw [he]
      have hk2 : c₂.cost = (execs (ldR 9 r) ω c').cost := by rw [he]
      have ho2 : c₂.coins = c'.coins := by
        rw [show c₂.coins = (execs (ldR 9 r) ω c').coins by rw [he]]
        exact execs_coins_plain (plain_ldR 9 r) ω c'
      have hV2 : VS K (c₂.tick 1) = VS K c' := by
        show (Vm K c₂.mem, c₂.coins) = (Vm K c'.mem, c'.coins)
        rw [hm2, b, ho2]
      have hVc : VS K (c.tick (testCost 9 c)) = VS K c := rfl
      have ht2 : (c₂.tick 1).cost = c₂.cost + 1 := rfl
      have hct2 : (c.tick (testCost 9 c)).cost = c.cost + testCost 9 c := rfl
      rw [hVc] at hμ hΦ hk
      rw [hct2] at hk
      have ht1 : (c₂.tick 1).mem = c₂.mem := rfl
      refine ⟨⟨by rw [ht1, hm2]; exact a, by rw [ht1, hm2, d, b], by rw [hV2]; exact hI',
        ?_⟩, by rw [hV2]; exact hμ⟩
      rw [hV2, ht2, hk2]
      simp only [ovh] at hΦ
      push_cast at hk ⊢
      have : ((execs (ldR 9 r) ω c').cost : ℝ) ≤
          c'.cost + 3 * Pc K (wordLen (Vm K c'.mem 1 r)) := by exact_mod_cast k
      have : (testCost 9 c : ℝ) ≤ Pc K (wordLen (Vm K c.mem 1 r)) := by exact_mod_cast tc
      have : (1 : ℝ) ≤ Pc K (wordLen (Vm K c.mem 1 r)) := by
        exact_mod_cast lin_le_Pc (K := K) _ 1 (by omega)
      simp only [VS] at *
      linarith
  have hs := spec_seq (spec_straight_pre (ldR 9 r) (nonJump_ldR 9 r)
      (fun c => CtxM K low c.mem ∧ I (VS K c) (VS K c))) hw
    (fun c c' _ _ _ ⟨e, hc, hI⟩ => by
      subst e
      obtain ⟨a, b, d, _⟩ := execs_test r hr c hc
      have ho : (execs (ldR 9 r) ω c).coins = c.coins := execs_coins_plain (plain_ldR 9 r) ω c
      have hV : VS K { execs (ldR 9 r) ω c with pc := 0 } = VS K c := by
        show (Vm K (execs (ldR 9 r) ω c).mem, (execs (ldR 9 r) ω c).coins) = _
        rw [b, ho]; rfl
      exact ⟨a, by rw [hpc, d, b], by rw [hV]; exact hI⟩)
  refine hs.conseq (fun c _ h => h) ?_
  rintro c c' _ _ ⟨hc, hI⟩ ⟨c1, _, ⟨he, -⟩, cf, _, ⟨hcf, h9, hIf, hcost⟩, hneg, rfl⟩
  obtain ⟨a, b, d, k⟩ := execs_test r hr c hc
  have hm1 : c1.mem = (execs (ldR 9 r) ω c).mem := by rw [he]
  have hk1 : c1.cost = (execs (ldR 9 r) ω c).cost := by rw [he]
  have ho1 : c1.coins = c.coins := by
    rw [show c1.coins = (execs (ldR 9 r) ω c).coins by rw [he]]
    exact execs_coins_plain (plain_ldR 9 r) ω c
  have hV1 : VS K c1 = VS K c := by
    show (Vm K c1.mem, c1.coins) = _
    rw [hm1, b, ho1]; rfl
  have hVf : VS K (((cf.tick (testCost 9 cf)).tick 1 : Config)) = VS K cf := rfl
  rw [hV1, hk1] at hcost
  rw [hV1] at hIf
  have hneg' : (VS K cf).1 1 r ≤ 0 := by show Vm K cf.mem 1 r ≤ 0; rw [← h9]; exact hneg
  refine ⟨hcf, ⟨by rw [hVf]; exact hIf, hneg'⟩, ?_⟩
  have hf := hfin _ _ hIf hneg'
  have tc := testCost_le (K := K) cf
  rw [h9] at tc
  simp only [Config.tick, ovh] at hf ⊢
  push_cast
  have : ((execs (ldR 9 r) ω c).cost : ℝ) ≤
      c.cost + 3 * Pc K (wordLen (Vm K c.mem 1 r)) := by exact_mod_cast k
  have : (testCost 9 cf : ℝ) ≤ Pc K (wordLen (Vm K cf.mem 1 r)) := by exact_mod_cast tc
  have : (1 : ℝ) ≤ Pc K (wordLen (Vm K c.mem 1 r)) := by
    exact_mod_cast lin_le_Pc (K := K) _ 1 (by omega)
  simp only [VS] at *
  linarith

end VTc

end TOP
end SubsetSumPartialMatch.SubsetSum



namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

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

/-! ## Reading `n` coins into frame `tb` -/

section Rand
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

theorem VTc_seqF {B₁ B₂ : Block} {P₁ P₂ : Sk → Prop} {F₁ F₂ : Sk → Sk} {C₁ C₂ : Sk → ℝ}
    (h₁ : VTc K low ω B₁ P₁ (fun s s' => s' = F₁ s) C₁)
    (h₂ : VTc K low ω B₂ P₂ (fun s s' => s' = F₂ s) C₂)
    (hmid : ∀ s, P₁ s → P₂ (F₁ s)) :
    VTc K low ω (B₁.seq B₂) P₁ (fun s s' => s' = F₂ (F₁ s)) (fun s => C₁ s + C₂ (F₁ s)) :=
  (VTc_seq h₁ h₂ (fun s s' h e => e ▸ hmid s h) _ (fun s s' _ e => by rw [e])).conseq
    (fun _ h => h) (fun s s'' _ ⟨s', e1, e2⟩ => by rw [e2, e1]) (fun _ _ => le_rfl)

theorem VTc_of_VTF {B : Block} {P : St → Prop} {F : St → St} {C : St → ℝ}
    (h : VT K low ω B P (fun σ σ' => σ' = F σ) C) :
    VTc K low ω B (fun s => P s.1) (fun s s' => s' = (F s.1, s.2)) (fun s => C s.1) :=
  (VTc_of_VT h).conseq (fun _ h => h) (fun s s' _ ⟨e1, e2⟩ => Prod.ext e1 e2) (fun _ _ => le_rfl)

def bitv (b : Bool) : ℤ := if b then 1 else 0

theorem wordLen_bitv (b : Bool) : wordLen (bitv b) ≤ 2 := by
  unfold bitv; split_ifs <;> simp [wordLen_one, wordLen_zero]

def randBody (rT rI rR rB r1 : ℕ) : Block :=
  (((S1 (pRand rB)).seq (S1 (pWr rT rI rB))).seq (S1 (pAdd rI rI r1))).seq (S1 (pSub rR rR r1))

def randLoop (rT rI rR rB r1 : ℕ) : Block := vWhile rR (randBody rT rI rR rB r1)

theorem VTc_randLoop {rT rI rR rB r1 : ℕ} (hT : rT < 100) (hI : rI < 100) (hR : rR < 100)
    (hB : rB < 100) (h1 : r1 < 100)
    (d1 : rT ≠ rI) (d2 : rT ≠ rR) (d3 : rT ≠ rB) (d4 : rI ≠ rR) (d5 : rI ≠ rB) (d6 : rR ≠ rB)
    (d7 : r1 ≠ rI) (d8 : r1 ≠ rR) (d9 : r1 ≠ rB)
    (tb n Wb : ℕ) (htb : 1 < tb) (htbK : tb < K) (hW2 : 2 ≤ Wb)
    (hWn : wordLen (n : ℤ) ≤ Wb) (hWt : wordLen (tb : ℤ) ≤ Wb) :
    VTc K low ω (randLoop rT rI rR rB r1)
      (fun s => s.1 1 rT = tb ∧ s.1 1 rI = 0 ∧ s.1 1 rR = n ∧ s.1 1 r1 = 1)
      (fun s s' => (∀ i < n, s'.1 tb i = bitv (ω (s.2 + i))) ∧
        (∀ t i, t ≠ 1 → ¬ (t = tb ∧ i < n) → s'.1 t i = s.1 t i) ∧
        RAgr s.1 s'.1 [rI, rR, rB] ∧ s'.2 = s.2 + n)
      (fun _ => (7 * n + 2) * U K Wb) := by
  have hU := U_nonneg (K := K) Wb
  have hUle : ∀ X, X ≤ 3 * Wb → (4 * Pc K X : ℝ) ≤ U K Wb := fun X hX => by
    exact_mod_cast Pc_le_U (K := K) hX 4 (by norm_num)
  let I : Sk → Sk → Prop := fun s₀ s =>
    s₀.1 1 rT = tb ∧ s₀.1 1 r1 = 1 ∧ s₀.1 1 rR = n ∧
    ∃ k ≤ n, s.2 = s₀.2 + k ∧ s.1 1 rI = k ∧ s.1 1 rR = ((n - k : ℕ) : ℤ) ∧
      (∀ i < k, s.1 tb i = bitv (ω (s₀.2 + i))) ∧
      (∀ t i, t ≠ 1 → ¬ (t = tb ∧ i < k) → s.1 t i = s₀.1 t i) ∧
      RAgr s₀.1 s.1 [rI, rR, rB]
  let Φ : Sk → Sk → ℝ := fun _ s => (s.1 1 rR).toNat * (7 * U K Wb) + U K Wb
  have hw := VTc_while (K := K) (low := low) (ω := ω) hR (B := randBody rT rI rR rB r1) I (fun _ s => (s.1 1 rR).toNat) Φ
    (fun _ _ => 4 * U K Wb) ?body ?fin
  · refine hw.conseq ?_ ?_ ?_
    · rintro s ⟨e1, e2, e3, e4⟩
      exact ⟨e1, e4, e3, 0, by omega, by simp, e2, by simpa using e3, fun i h => by omega,
        fun _ _ _ _ => rfl, RAgr.refl _ _⟩
    · rintro s s' _ ⟨⟨e1, e2, e3, k, hk, hco, hi, hr, hbits, hfr, hag⟩, hneg⟩
      have : k = n := by omega
      subst this
      exact ⟨hbits, hfr, hag, hco⟩
    · rintro s ⟨e1, e2, e3, e4⟩
      simp only [Φ, ovh, e3, Int.toNat_natCast]
      have := hUle (wordLen (n : ℤ)) (by omega)
      push_cast
      rw [show (7 * (n : ℝ) + 2) * U K Wb = n * (7 * U K Wb) + 2 * U K Wb by ring]
      linarith
  case fin =>
    rintro s₀ s ⟨e1, e2, e3, k, hk, hco, hi, hr, _⟩ hneg
    simp only [Φ, ovh]
    have h0 : s.1 1 rR = 0 := by omega
    rw [h0]
    have := hUle 1 (by omega)
    simp [wordLen_zero]
    linarith
  case body =>
    intro s₀
    let P₁ : Sk → Prop := fun s => I s₀ s ∧ 0 < s.1 1 rR
    have key : ∀ s, P₁ s → ∃ k < n, s.2 = s₀.2 + k ∧ s.1 1 rI = k ∧
        s.1 1 rR = ((n - k : ℕ) : ℤ) ∧ s.1 1 rT = tb ∧ s.1 1 r1 = 1 ∧
        (∀ i < k, s.1 tb i = bitv (ω (s₀.2 + i))) ∧
        (∀ t i, t ≠ 1 → ¬ (t = tb ∧ i < k) → s.1 t i = s₀.1 t i) ∧
        RAgr s₀.1 s.1 [rI, rR, rB] := by
      rintro s ⟨⟨e1, e2, e3, k, hk, hco, hi, hr, hbits, hfr, hag⟩, hpos⟩
      refine ⟨k, by omega, hco, hi, hr, by rw [hag rT (by simp [d1, d2, d3])]; exact e1,
        by rw [hag r1 (by simp [d7, d8, d9])]; exact e2, hbits, hfr, hag⟩
    have wk : ∀ k, k ≤ n → wordLen (k : ℤ) ≤ Wb := fun k hk =>
      le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; omega)) hWn
    have hr := (VTc_rand (K := K) (low := low) (ω := ω) rB hB).conseq (P' := P₁)
      (fun _ _ => trivial) (fun _ _ _ h => h) (fun _ _ => le_rfl)
    have hwr := VTc_of_VTF (VT_wr (K := K) (low := low) (ω := ω) Wb rT rI rB hT hI hB)
    have had := VTc_of_VTF (VT_add (K := K) (low := low) (ω := ω) Wb rI rI r1 hI hI h1)
    have hsb := VTc_of_VTF (VT_sub (K := K) (low := low) (ω := ω) Wb rR rR r1 hR hR h1)
    have hs := VTc_seqF (VTc_seqF (VTc_seqF hr hwr ?m1) had ?m2) hsb ?m3
    case m1 =>
      intro s hP
      obtain ⟨k, hk, hco, hi, hr, hT', h1', _⟩ := key s hP
      simp only [vupd_reg_ne _ _ _ _ d3, vupd_reg_ne _ _ _ _ d5, vupd_same, hT', hi]
      exact ⟨by positivity, by exact_mod_cast htbK, by positivity, hWt, wk k hk.le,
        le_trans (wordLen_bitv _) hW2⟩
    case m2 =>
      intro s hP
      obtain ⟨k, hk, hco, hi, hr, hT', h1', _⟩ := key s hP
      have h1tb : (1 : ℕ) ≠ tb := by omega
      simp only [vupd_ne_t _ _ _ _ _ _ h1tb, vupd_reg_ne _ _ _ _ d3, vupd_reg_ne _ _ _ _ d5,
        vupd_reg_ne _ _ _ _ d9, vupd_reg_ne _ _ _ _ d7, vupd_same, hT', hi, h1', Int.toNat_natCast]
      exact ⟨wk k hk.le, by rw [wordLen_one]; exact hW2⟩
    case m3 =>
      intro s hP
      obtain ⟨k, hk, hco, hi, hr, hT', h1', _⟩ := key s hP
      have h1tb : (1 : ℕ) ≠ tb := by omega
      simp only [vupd_ne_t _ _ _ _ _ _ h1tb, vupd_reg_ne _ _ _ _ d3, vupd_reg_ne _ _ _ _ d5,
        vupd_reg_ne _ _ _ _ d9, vupd_reg_ne _ _ _ _ d6, vupd_reg_ne _ _ _ _ d7, vupd_reg_ne _ _ _ _ d4.symm,
        vupd_reg_ne _ _ _ _ d8, vupd_same, hT', hi, h1', hr, Int.toNat_natCast]
      exact ⟨wk (n - k) (by omega), by rw [wordLen_one]; exact hW2⟩
    refine hs.conseq (fun s h => h) ?_ ?_
    · intro s s' hP he
      obtain ⟨k, hk, hco, hi, hr, hT', h1', hbits, hfr, hag⟩ := key s hP
      have h1tb : (1 : ℕ) ≠ tb := by omega
      have E1 : s'.1 = vupd (vupd (vupd (vupd s.1 1 rB (bitv (ω s.2))) tb k (bitv (ω s.2)))
          1 rI ((k : ℤ) + 1)) 1 rR (((n - k : ℕ) : ℤ) - 1) := by
        rw [he]
        simp only [vupd_ne_t _ _ _ _ _ _ h1tb, vupd_reg_ne _ _ _ _ d3, vupd_reg_ne _ _ _ _ d5,
          vupd_reg_ne _ _ _ _ d9, vupd_reg_ne _ _ _ _ d6, vupd_reg_ne _ _ _ _ d7, vupd_reg_ne _ _ _ _ d4.symm,
          vupd_reg_ne _ _ _ _ d8, vupd_same, hT', hi, h1', hr, Int.toNat_natCast]
        rfl
      have E2 : s'.2 = s.2 + 1 := by rw [he]
      obtain ⟨e1, e2, e3, -⟩ := hP.1
      have hrr' : s'.1 1 rR = ((n - (k + 1) : ℕ) : ℤ) := by
        rw [E1, vupd_same]; push_cast [show k + 1 ≤ n by omega, show k ≤ n by omega]; ring
      refine ⟨⟨e1, e2, e3, k + 1, by omega, by rw [E2, hco]; ring, ?_, hrr', ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [E1, vupd_reg_ne _ _ _ _ d4, vupd_same]; push_cast; ring
      · intro i hi'
        rw [E1, vupd_ne_t _ _ _ _ _ _ h1tb.symm, vupd_ne_t _ _ _ _ _ _ h1tb.symm, vupd_apply]
        split_ifs with h
        · rw [h.2, hco]
        · rw [vupd_ne_t _ _ _ _ _ _ h1tb.symm]; exact hbits i (by omega)
      · intro t i ht hn
        rw [E1, vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht, vupd_apply]
        split_ifs with h
        · exact absurd ⟨h.1, by omega⟩ hn
        · rw [vupd_ne_t _ _ _ _ _ _ ht]; exact hfr t i ht (fun ⟨h1, h2⟩ => hn ⟨h1, by omega⟩)
      · intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
        rw [E1, vupd_reg_ne _ _ _ _ hx.2.1, vupd_reg_ne _ _ _ _ hx.1, vupd_ne_t _ _ _ _ _ _ h1tb,
          vupd_reg_ne _ _ _ _ hx.2.2]
        exact hag x (by simp [hx.1, hx.2.1, hx.2.2])
      · show (s'.1 1 rR).toNat < (s.1 1 rR).toNat
        rw [hrr', hr]; simp only [Int.toNat_natCast]; omega
      · simp only [Φ, ovh]
        rw [hrr', hr]
        simp only [Int.toNat_natCast]
        have w1 := hUle (wordLen (((n - k : ℕ) : ℤ))) (by have := wk (n - k) (by omega); omega)
        have w2 := hUle (wordLen (((n - (k + 1) : ℕ) : ℤ))) (by have := wk (n - (k+1)) (by omega); omega)
        have : ((n - k : ℕ) : ℝ) = ((n - (k + 1) : ℕ) : ℝ) + 1 := by
          rw [show n - k = n - (k + 1) + 1 by omega]; push_cast; ring
        rw [this]
        nlinarith
    · intro s hP
      have hUr : 4 * (Pc K 2 : ℝ) ≤ U K Wb := hUle 2 (by omega)
      linarith

end Rand

/-! ## Reading a binary number (least significant bit first) from a frame -/

section Bits
variable {K : ℕ} {low : ℕ → ℤ} {ω : ℕ → Bool}

def bitsBody (rT rC rV rA rP : ℕ) : Block :=
  (((S1 (pRd rV rT rC)).seq (S1 (pMul rV rV rP))).seq (S1 (pAdd rA rA rV))).seq (S1 (pAdd rP rP rP))

def bitsLoop (rT rC rR rV rA rP r1 : ℕ) : Block := vFor rC rR r1 (bitsBody rT rC rV rA rP)

theorem wordLen_natAbs_le {v : ℤ} {m : ℕ} (h : v.natAbs ≤ 2 ^ m) : wordLen v ≤ m + 2 := by
  have := wordLen_le_of_lt_two_pow (v := v) (m := m + 1)
    (lt_of_le_of_lt h (by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega))
  omega

theorem bitsum_bounds (f : ℕ → ℤ) (hf : ∀ i, f i = 0 ∨ f i = 1) (k : ℕ) :
    0 ≤ ∑ i ∈ Finset.range k, f i * 2 ^ i ∧ ∑ i ∈ Finset.range k, f i * 2 ^ i < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    rcases hf k with h | h <;> rw [h] <;> constructor <;> nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) k]

theorem VT_bitsLoop {rT rC rR rV rA rP r1 : ℕ} (hT : rT < 100) (hC : rC < 100) (hR : rR < 100)
    (hV : rV < 100) (hA : rA < 100) (hP : rP < 100) (h1 : r1 < 100)
    (d1 : rC ≠ rR) (d2 : rC ≠ r1) (d3 : rR ≠ r1) (d4 : rV ≠ rC) (d5 : rV ≠ rR) (d6 : rV ≠ r1)
    (d7 : rA ≠ rC) (d8 : rA ≠ rR) (d9 : rA ≠ r1) (d10 : rA ≠ rV) (d11 : rP ≠ rC) (d12 : rP ≠ rR)
    (d13 : rP ≠ r1) (d14 : rP ≠ rV) (d15 : rP ≠ rA) (d16 : rT ≠ rC) (d17 : rT ≠ rR)
    (d18 : rT ≠ rV) (d19 : rT ≠ rA) (d20 : rT ≠ rP)
    (tb b u Wb : ℕ) (htb : 1 < tb) (htbK : tb < K)
    (hWb : wordLen ((b + u : ℕ) : ℤ) ≤ Wb ∧ wordLen (tb : ℤ) ≤ Wb ∧ u + 3 ≤ Wb) :
    VT K low ω (bitsLoop rT rC rR rV rA rP r1)
      (fun σ => σ 1 rT = tb ∧ σ 1 rC = b ∧ σ 1 rR = u ∧ σ 1 r1 = 1 ∧ σ 1 rA = 0 ∧ σ 1 rP = 1 ∧
        ∀ i, σ tb (b + i) = 0 ∨ σ tb (b + i) = 1)
      (fun σ σ' => σ' 1 rA = ∑ i ∈ Finset.range u, σ tb (b + i) * 2 ^ i ∧
        (∀ t i, t ≠ 1 → σ' t i = σ t i) ∧ RAgr σ σ' [rC, rR, rV, rA, rP] ∧
        σ' 1 rC = b + u ∧ σ' 1 rR = 0)
      (fun _ => u * (4 * U K Wb + oFor K Wb) + 2 * oFor K Wb) := by
  let I : St → ℕ → St → Prop := fun σ₀ k σ =>
    σ₀ 1 rT = tb ∧ σ₀ 1 rC = b ∧ σ₀ 1 rR = u ∧ (∀ i, σ₀ tb (b + i) = 0 ∨ σ₀ tb (b + i) = 1) ∧
    σ 1 rA = ∑ i ∈ Finset.range k, σ₀ tb (b + i) * 2 ^ i ∧ σ 1 rP = 2 ^ k ∧
    (∀ t i, t ≠ 1 → σ t i = σ₀ t i) ∧ RAgr σ₀ σ [rC, rR, rV, rA, rP]
  have hfor := VT_for (K := K) (low := low) (ω := ω) hC hR h1 d1 d2 d3
    (B := bitsBody rT rC rV rA rP) u Wb I (4 * U K Wb)
    (by have := U_nonneg (K := K) Wb; linarith) ?hI ?hB
  · refine hfor.conseq ?_ ?_ ?_
    · rintro σ ⟨e1, e2, e3, e4, e5, e6, hb⟩
      refine ⟨⟨e1, e2, e3, hb, by rw [e5]; simp, by rw [e6]; simp, fun _ _ _ => rfl,
        RAgr.refl _ _⟩, e3, e4, by rw [e2]; positivity, ?_, ?_⟩
      · rw [e2]; push_cast at hWb ⊢; exact hWb.1
      · exact le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; omega)) hWb.1
    · rintro σ σ' ⟨e1, e2, e3, e4, e5, e6, hb⟩ ⟨⟨_, _, _, _, hacc, _, hfr, hag⟩, hrr, hrt, _⟩
      exact ⟨hacc, hfr, hag, by rw [hrt, e2], hrr⟩
    · intro _ _; exact le_rfl
  case hI =>
    rintro σ₀ k σ v w ⟨e1, e2, e3, hb, hacc, hpw, hfr, hag⟩
    refine ⟨e1, e2, e3, hb, ?_, ?_, fun t i ht => ?_, fun x hx => ?_⟩
    · rw [vupd_reg_ne _ _ _ _ d8, vupd_reg_ne _ _ _ _ d7]; exact hacc
    · rw [vupd_reg_ne _ _ _ _ d12, vupd_reg_ne _ _ _ _ d11]; exact hpw
    · rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]; exact hfr t i ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [vupd_reg_ne _ _ _ _ hx.2.1, vupd_reg_ne _ _ _ _ hx.1]; exact hag x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2])
  case hB =>
    intro σ₀ k hk
    let P₁ : St → Prop := fun σ => I σ₀ k σ ∧ σ 1 rR = ((u - k : ℕ) : ℤ) ∧
        σ 1 rC = σ₀ 1 rC + k ∧ σ 1 r1 = 1
    have key : ∀ σ, P₁ σ → σ 1 rT = tb ∧ σ 1 rC = ((b + k : ℕ) : ℤ) ∧
        σ tb (b + k) = σ₀ tb (b + k) ∧ (σ₀ tb (b + k) = 0 ∨ σ₀ tb (b + k) = 1) ∧
        σ 1 rA = ∑ i ∈ Finset.range k, σ₀ tb (b + i) * 2 ^ i ∧ σ 1 rP = 2 ^ k ∧
        σ 1 r1 = 1 := by
      rintro σ ⟨⟨e1, e2, e3, hb, hacc, hpw, hfr, hag⟩, hrr, hrc, hr1⟩
      refine ⟨by rw [hag rT (by simp [d16, d17, d18, d19, d20])]; exact e1,
        by rw [hrc, e2]; push_cast; ring, hfr tb _ (by omega), hb k, hacc, hpw, hr1⟩
    have wpow : ∀ j, j ≤ u → wordLen ((2 : ℤ) ^ j) ≤ Wb := fun j hj =>
      le_trans (wordLen_natAbs_le (m := j) (by rw [Int.natAbs_pow]; simp)) (by omega)
    have wx : ∀ x : ℤ, (x = 0 ∨ x = 1) → wordLen x ≤ 2 := by
      rintro x (rfl | rfl) <;> simp [wordLen_zero, wordLen_one]
    have hrd := (VT_rd (K := K) (low := low) (ω := ω) Wb rV rT rC hV hT hC).conseq (P' := P₁)
      (fun σ hP' => by
        obtain ⟨k1, k2, k3, k4, -⟩ := key σ hP'
        simp only [k1, k2, Int.toNat_natCast]
        refine ⟨by positivity, by exact_mod_cast htbK, by positivity, hWb.2.1,
          le_trans (wordLen_mono (by simp only [Int.natAbs_natCast]; omega)) hWb.1, ?_⟩
        rw [k3]; exact le_trans (wx _ k4) (by omega))
      (fun _ _ _ h => h) (fun _ _ => le_rfl)
    have hmul := VT_mul (K := K) (low := low) (ω := ω) Wb rV rV rP hV hV hP
    have hadd := VT_add (K := K) (low := low) (ω := ω) Wb rA rA rV hA hA hV
    have hpw := VT_add (K := K) (low := low) (ω := ω) Wb rP rP rP hP hP hP
    have kb : ∀ σ, P₁ σ → (0 ≤ ∑ i ∈ Finset.range k, σ₀ tb (b + i) * 2 ^ i ∧
        ∑ i ∈ Finset.range k, σ₀ tb (b + i) * 2 ^ i < 2 ^ k) := fun σ hP' =>
      bitsum_bounds (fun i => σ₀ tb (b + i)) hP'.1.2.2.2.1 k
    have wacc : ∀ σ, P₁ σ → wordLen (∑ i ∈ Finset.range k, σ₀ tb (b + i) * 2 ^ i) ≤ k + 2 :=
      fun σ hP' => wordLen_natAbs_le (by
        obtain ⟨h0, h1⟩ := kb σ hP'
        have : (∑ i ∈ Finset.range k, σ₀ tb (b + i) * 2 ^ i).natAbs < 2 ^ k := by
          zify; rw [abs_of_nonneg h0]; exact_mod_cast h1
        omega)
    have wxp : ∀ x : ℤ, (x = 0 ∨ x = 1) → wordLen (x * 2 ^ k) ≤ k + 2 := by
      rintro x (rfl | rfl)
      · simp [wordLen_zero]
      · simpa using wordLen_natAbs_le (v := (2 : ℤ) ^ k) (m := k) (by rw [Int.natAbs_pow]; simp)
    have hs := VT_seqF (VT_seqF (VT_seqF hrd hmul ?m1) hadd ?m2) hpw ?m3
    case m1 =>
      intro σ hP'
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key σ hP'
      simp only [vupd_same, vupd_reg_ne _ _ _ _ d14, k1, k2, k6, Int.toNat_natCast, k3]
      exact ⟨le_trans (wx _ k4) (by omega), wpow k hk.le⟩
    case m2 =>
      intro σ hP'
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key σ hP'
      simp only [vupd_same, vupd_vupd_same, vupd_reg_ne _ _ _ _ d14, vupd_reg_ne _ _ _ _ d10,
        k1, k2, k5, k6, Int.toNat_natCast, k3]
      exact ⟨le_trans (wacc σ hP') (by omega), le_trans (wxp _ k4) (by omega)⟩
    case m3 =>
      intro σ hP'
      obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key σ hP'
      simp only [vupd_same, vupd_vupd_same, vupd_reg_ne _ _ _ _ d14, vupd_reg_ne _ _ _ _ d10,
        vupd_reg_ne _ _ _ _ d15, k1, k2, k5, k6, Int.toNat_natCast, k3]
      exact ⟨wpow k hk.le, wpow k hk.le⟩
    refine hs.conseq (fun σ h => h) ?_ (fun _ _ => by linarith)
    intro σ σ' hP' he
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key σ hP'
    obtain ⟨⟨e1, e2, e3, hb, hacc, hpw', hfr, hag⟩, hrr, hrc, hr1⟩ := hP'
    have E : σ' = vupd (vupd (vupd σ 1 rV (σ₀ tb (b + k) * 2 ^ k)) 1 rA
        ((∑ i ∈ Finset.range k, σ₀ tb (b + i) * 2 ^ i) + σ₀ tb (b + k) * 2 ^ k)) 1 rP
        (2 ^ k + 2 ^ k) := by
      rw [he]
      simp only [vupd_same, vupd_vupd_same, vupd_reg_ne _ _ _ _ d14, vupd_reg_ne _ _ _ _ d10,
        vupd_reg_ne _ _ _ _ d15, k1, k2, k5, k6, Int.toNat_natCast, k3]
    rw [E]
    refine ⟨⟨e1, e2, e3, hb, ?_, ?_, fun t i ht => ?_, fun x hx => ?_⟩, ?_, ?_, ?_⟩
    · rw [vupd_reg_ne _ _ _ _ d15.symm, vupd_same, Finset.sum_range_succ]
    · rw [vupd_same, pow_succ]; ring
    · rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]
      exact hfr t i ht
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      rw [vupd_reg_ne _ _ _ _ hx.2.2.2.2, vupd_reg_ne _ _ _ _ hx.2.2.2.1,
        vupd_reg_ne _ _ _ _ hx.2.2.1]
      exact hag x (by simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2])
    · rw [vupd_reg_ne _ _ _ _ d12.symm, vupd_reg_ne _ _ _ _ d8.symm, vupd_reg_ne _ _ _ _ d5.symm]
    · rw [vupd_reg_ne _ _ _ _ d11.symm, vupd_reg_ne _ _ _ _ d7.symm, vupd_reg_ne _ _ _ _ d4.symm]
    · rw [vupd_reg_ne _ _ _ _ d13.symm, vupd_reg_ne _ _ _ _ d9.symm, vupd_reg_ne _ _ _ _ d6.symm]
      exact hr1

end Bits

end TOP
end SubsetSumPartialMatch.SubsetSum



namespace SubsetSumPartialMatch.SubsetSum
namespace TOP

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

end TOP
end SubsetSumPartialMatch.SubsetSum


