-- Prove2me | Definitions.hex_85.hex_88.Def_CCT_TM_SCCB
-- name    : CCT_TM_SCCB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:20:06.912777+00:00
-- url     : https://prove2.me/theorems/85889273-7bb7-55ab-9508-d26bc4949605
-- title:
--   Kosaraju strongly connected components, part 2
-- statement:
--   Second half of the verified Kosaraju algorithm: reverse search in decreasing finish order assigning each vertex a leader; two vertices get the same leader exactly when they are mutually reachable. Cost $O(n+|E|)$.
--
--   **Formalization Note** Support unit for the verified terminal machine (`terminal_machine_realization`).
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (STOC 2027 paper 665), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/665.pdf, Section 2 (2.1 forming parts, 2.2 common predecessors, 2.3 mass separators), word-RAM implementation for terminal_machine_realization.

import Definitions.hex_b2.hex_4a.Def_CCT_TM_SCCA

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem scc_b2_start (K M : ℕ) (A : ISt) (k x r : ℕ)
    (hR : 100 + 32 * M + 64 ≤ K) (hkM : k ≤ M) (hxM : x ≤ M) (hrM : r ≤ M)
    (hi : A.v sccI = k) (hsp : A.v sccSP = 0) (hone : A.v vONE = 1) (hk : 0 < k)
    (hx : A.a aFin (k - 1) = x) (hcol : A.a aCol x = 2) (hr : A.a aRS x = r) :
    wp K sccBody2 (fun B => sccPost2 A B (k - 1) 1 x
      (fun l => if l = x then 3 else A.a aCol l)
      (fun l => if l = x then (x : ℤ) else A.a aComp l)
      (fun l => if l = 0 then (x : ℤ) else A.a aStk l)
      (fun l => if l = x then (r : ℤ) else A.a aPtr l)) A := by
  have e1 : ((k : ℤ) - 1).toNat = k - 1 := by omega
  have e4 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  simp only [sccBody2, sccRDfs, sccREdge, sccRPush, sccRPop, sccK, sccStart, seqs, wp,
    ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, ISt.setv_e, ISt.seta_e, sccI, sccSP, sccCNT, sccX,
    sccP, sccT, sccY, sccC, sccD, sccZ, sccU, sccL, vN, vONE, aCol, aStk, aPtr, aRS, aFin, aRA, aEF,
    IWin, sccPost2, sccFrm, aComp] at *
  simp [hi, hsp, hone, hx, hcol, hr, e1, e4, hk]
  split_ands
  all_goals first
    | (intro w hw; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv w hw
       simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
    | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
    | (rw [abs_le]; constructor <;> omega)
    | omega
    | (push_cast; ring)

theorem scc_b2_kskip (K M : ℕ) (A : ISt) (k x : ℕ) (L c : ℤ)
    (hR : 100 + 32 * M + 64 ≤ K) (hkM : k ≤ M) (hxM : x ≤ M)
    (hi : A.v sccI = k) (hsp : A.v sccSP = 0) (hone : A.v vONE = 1) (hk : 0 < k) (hL : A.v sccL = L)
    (hx : A.a aFin (k - 1) = x) (hcol : A.a aCol x = c) (hc1 : 3 ≤ c) (hc2 : c ≤ 4) :
    wp K sccBody2 (fun B => sccPost2 A B (k - 1) 0 L (A.a aCol) (A.a aComp) (A.a aStk)
      (A.a aPtr)) A := by
  have e1 : ((k : ℤ) - 1).toNat = k - 1 := by omega
  have e4 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hc3 : ¬ c - 3 < 0 := by omega
  simp only [sccBody2, sccRDfs, sccREdge, sccRPush, sccRPop, sccK, sccStart, seqs, wp,
    ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, ISt.setv_e, ISt.seta_e, sccI, sccSP, sccCNT, sccX,
    sccP, sccT, sccY, sccC, sccD, sccZ, sccU, sccL, vN, vONE, aCol, aStk, aPtr, aRS, aFin, aRA, aEF,
    IWin, sccPost2, sccFrm, aComp] at *
  simp [hi, hsp, hone, hx, hcol, e1, e4, hk, hL, hc3]
  split_ands
  all_goals first
    | (intro w hw; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv w hw
       simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
    | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
    | (rw [abs_le]; constructor <;> omega)
    | omega
    | (push_cast; ring)

theorem scc_b2_push (K M : ℕ) (A : ISt) (k sp y p r1 z rz : ℕ) (ra L : ℤ)
    (hR : 100 + 32 * M + 64 ≤ K) (hkM : k ≤ M) (hspM : sp + 1 ≤ M) (hyM : y + 1 ≤ M) (hr1M : r1 ≤ M)
    (hzM : z ≤ M) (hrzM : rz ≤ M) (hraM : ra ≤ M)
    (hi : A.v sccI = k) (hsp : A.v sccSP = sp) (hone : A.v vONE = 1) (hL : A.v sccL = L)
    (hsp0 : 0 < sp)
    (hy : A.a aStk (sp - 1) = y) (hp : A.a aPtr y = p) (hr1 : A.a aRS (y + 1) = r1)
    (hpq : p < r1) (hra : A.a aRA p = ra) (hz : A.a aEF ra.toNat = z)
    (hcol : A.a aCol z = 2) (hrz : A.a aRS z = rz) :
    wp K sccBody2 (fun B => sccPost2 A B k (sp + 1) L
      (fun l => if l = z then 3 else A.a aCol l)
      (fun l => if l = z then L else A.a aComp l)
      (fun l => if l = sp then (z : ℤ) else A.a aStk l)
      (fun l => if l = z then (rz : ℤ) else if l = y then (p + 1 : ℤ) else A.a aPtr l)) A := by
  have e1 : ((sp : ℤ) - 1).toNat = sp - 1 := by omega
  have e2 : ((y : ℤ) + 1).toNat = y + 1 := by omega
  simp only [sccBody2, sccRDfs, sccREdge, sccRPush, sccRPop, sccK, sccStart, seqs, wp,
    ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, ISt.setv_e, ISt.seta_e, sccI, sccSP, sccCNT, sccX,
    sccP, sccT, sccY, sccC, sccD, sccZ, sccU, sccL, vN, vONE, aCol, aStk, aPtr, aRS, aFin, aRA, aEF,
    IWin, sccPost2, sccFrm, aComp] at *
  by_cases hra0 : ra < 0
  · have hz0 : A.a 10 0 = z := by rw [Int.toNat_of_nonpos hra0.le] at hz; exact hz
    simp [hi, hsp, hone, hcol, hr1, hy, hp, hra, hz0, hrz, e1, e2, hra0, hsp0, hpq, hL]
    split_ands
    all_goals first
      | (intro w hw; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv w hw
         simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
      | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
      | (rw [abs_le]; constructor <;> omega)
      | omega
      | (push_cast; ring)
  · simp [hi, hsp, hone, hcol, hr1, hy, hp, hra, hz, hrz, e1, e2, hra0, hsp0, hpq, hL]
    split_ands
    all_goals first
      | (intro w hw; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv w hw
         simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
      | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
      | (rw [abs_le]; constructor <;> omega)
      | omega
      | (push_cast; ring)

theorem scc_b2_skip (K M : ℕ) (A : ISt) (k sp y p r1 z : ℕ) (ra L c : ℤ)
    (hR : 100 + 32 * M + 64 ≤ K) (hkM : k ≤ M) (hspM : sp + 1 ≤ M) (hyM : y + 1 ≤ M) (hr1M : r1 ≤ M)
    (hzM : z ≤ M) (hraM : ra ≤ M)
    (hi : A.v sccI = k) (hsp : A.v sccSP = sp) (hone : A.v vONE = 1) (hL : A.v sccL = L)
    (hsp0 : 0 < sp)
    (hy : A.a aStk (sp - 1) = y) (hp : A.a aPtr y = p) (hr1 : A.a aRS (y + 1) = r1)
    (hpq : p < r1) (hra : A.a aRA p = ra) (hz : A.a aEF ra.toNat = z)
    (hcol : A.a aCol z = c) (hc1 : 3 ≤ c) (hc2 : c ≤ 4) :
    wp K sccBody2 (fun B => sccPost2 A B k sp L (A.a aCol) (A.a aComp) (A.a aStk)
      (fun l => if l = y then (p + 1 : ℤ) else A.a aPtr l)) A := by
  have e1 : ((sp : ℤ) - 1).toNat = sp - 1 := by omega
  have e2 : ((y : ℤ) + 1).toNat = y + 1 := by omega
  have hc3 : ¬ c - 3 < 0 := by omega
  simp only [sccBody2, sccRDfs, sccREdge, sccRPush, sccRPop, sccK, sccStart, seqs, wp,
    ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, ISt.setv_e, ISt.seta_e, sccI, sccSP, sccCNT, sccX,
    sccP, sccT, sccY, sccC, sccD, sccZ, sccU, sccL, vN, vONE, aCol, aStk, aPtr, aRS, aFin, aRA, aEF,
    IWin, sccPost2, sccFrm, aComp] at *
  by_cases hra0 : ra < 0
  · have hz0 : A.a 10 0 = z := by rw [Int.toNat_of_nonpos hra0.le] at hz; exact hz
    simp [hi, hsp, hone, hcol, hr1, hy, hp, hra, hz0, e1, e2, hra0, hsp0, hpq, hL, hc3]
    split_ands
    all_goals first
      | (intro w hw; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv w hw
         simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
      | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
      | (rw [abs_le]; constructor <;> omega)
      | omega
      | (push_cast; ring)
  · simp [hi, hsp, hone, hcol, hr1, hy, hp, hra, hz, e1, e2, hra0, hsp0, hpq, hL, hc3]
    split_ands
    all_goals first
      | (intro w hw; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv w hw
         simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
      | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
      | (rw [abs_le]; constructor <;> omega)
      | omega
      | (push_cast; ring)

theorem scc_b2_pop (K M : ℕ) (A : ISt) (k sp y p r1 : ℕ) (L : ℤ)
    (hR : 100 + 32 * M + 64 ≤ K) (hkM : k ≤ M) (hspM : sp + 1 ≤ M) (hyM : y + 1 ≤ M) (hpM : p ≤ M)
    (hr1M : r1 ≤ M)
    (hi : A.v sccI = k) (hsp : A.v sccSP = sp) (hone : A.v vONE = 1) (hL : A.v sccL = L)
    (hsp0 : 0 < sp)
    (hy : A.a aStk (sp - 1) = y) (hp : A.a aPtr y = p) (hr1 : A.a aRS (y + 1) = r1)
    (hpq : r1 ≤ p) :
    wp K sccBody2 (fun B => sccPost2 A B k (sp - 1) L
      (fun l => if l = y then 4 else A.a aCol l) (A.a aComp) (A.a aStk) (A.a aPtr)) A := by
  have e1 : ((sp : ℤ) - 1).toNat = sp - 1 := by omega
  have e2 : ((y : ℤ) + 1).toNat = y + 1 := by omega
  have e4 : ((sp - 1 : ℕ) : ℤ) = (sp : ℤ) - 1 := by omega
  have hpq' : ¬ (p : ℤ) - r1 < 0 := by omega
  simp only [sccBody2, sccRDfs, sccREdge, sccRPush, sccRPop, sccK, sccStart, seqs, wp,
    ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, ISt.setv_e, ISt.seta_e, sccI, sccSP, sccCNT, sccX,
    sccP, sccT, sccY, sccC, sccD, sccZ, sccU, sccL, vN, vONE, aCol, aStk, aPtr, aRS, aFin, aRA, aEF,
    IWin, sccPost2, sccFrm, aComp] at *
  simp [hi, hsp, hone, hr1, hy, hp, e1, e2, e4, hsp0, hpq', hL]
  split_ands
  all_goals first
    | (intro w hw; obtain ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := scc_frv w hw
       simp [h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19])
    | (intro t l h1 h2 h3 h4 h5; simp [h1, h2, h3, h4, h5])
    | (rw [abs_le]; constructor <;> omega)
    | omega
    | (push_cast; ring)

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

section Phase2

variable (n NE : ℕ) (ef et : ℕ → ℕ)

structure SccFin (fin : ℕ → ℤ) (cnt : ℕ) : Prop where
  cnt_le : cnt ≤ n
  ok : ∀ q < cnt, ∃ b < n, fin q = b
  inj : ∀ p < cnt, ∀ q < cnt, fin p = fin q → p = q
  all : ∀ x < n, ∃ q < cnt, fin q = x
  key : ∀ u < n, ∀ v, Relation.ReflTransGen (sccE NE ef et) u v →
    ∃ w, Relation.ReflTransGen (sccE NE ef et) u w ∧ Relation.ReflTransGen (sccE NE ef et) w u ∧
      ∃ p q, p ≤ q ∧ q < cnt ∧ fin p = v ∧ fin q = w

variable {n NE ef et}

theorem scc_I1_final {qs qa col stk ptr fin : ℕ → ℤ} {cnt : ℕ} (het : ∀ i < NE, et i < n)
    (h : SccI1 n NE ef et qs qa col stk ptr fin n 0 cnt) :
    SccFin n NE ef et fin cnt ∧ ∀ x < n, col x = 2 := by
  have hb : ∀ x < n, col x = 2 := by
    intro x hx
    rcases h.col3 x hx with h0 | h1 | h2
    · exact absurd h0 (h.roots x hx)
    · obtain ⟨p, hp, _⟩ := h.gray_stk x hx h1; omega
    · exact h2
  refine ⟨⟨scc_I1_cnt_le h, fun q hq => ?_, h.fin_inj, fun x hx => h.fin_all x hx (hb x hx),
    fun u hu v hv => ?_⟩, hb⟩
  · obtain ⟨b, hb', e, _⟩ := h.fin_ok q hq; exact ⟨b, hb', e⟩
  · obtain ⟨w, h1, h2, h3⟩ := h.key u hu (hb u hu) v hv
    refine ⟨w, h1, h2, ?_⟩
    rcases h3 with h3 | ⟨_, _, h4⟩
    · rw [hb w (scc_rtg_lt het hu h1)] at h3; norm_num at h3
    · exact h4

variable (n NE ef et) (rs ra fin : ℕ → ℤ) (cnt : ℕ)

structure SccI2 (col comp stk ptr : ℕ → ℤ) (k sp : ℕ) (L : ℤ) : Prop where
  k_le : k ≤ cnt
  col3 : ∀ x < n, col x = 2 ∨ col x = 3 ∨ col x = 4
  stk_ok : ∀ p < sp, ∃ s < n, stk p = s ∧ col s = 3 ∧ comp s = L
  stk_inj : ∀ p < sp, ∀ q < sp, stk p = stk q → p = q
  gray_stk : ∀ x < n, col x = 3 → ∃ p < sp, stk p = x
  ptr_ok : ∀ x < n, col x = 3 → rs x ≤ ptr x ∧ ptr x ≤ rs (x + 1) ∧
    ∀ j : ℕ, rs x ≤ j → (j : ℤ) < ptr x → col (ef (ra j).toNat) ≠ 2
  done : ∀ x < n, col x = 4 → ∀ e < NE, et e = x → col (ef e) ≠ 2
  comp_ok : ∀ x < n, col x ≠ 2 → ∃ c < n, comp x = c ∧ Relation.ReflTransGen (sccE NE ef et) x c ∧
    Relation.ReflTransGen (sccE NE ef et) c x
  comp_eq : ∀ x < n, ∀ y < n, col x ≠ 2 → col y ≠ 2 → Relation.ReflTransGen (sccE NE ef et) x y →
    Relation.ReflTransGen (sccE NE ef et) y x → comp x = comp y
  closed : ∀ x < n, col x ≠ 2 → (sp = 0 ∨ comp x ≠ L) → ∀ y < n,
    Relation.ReflTransGen (sccE NE ef et) x y → Relation.ReflTransGen (sccE NE ef et) y x → col y ≠ 2
  fin_asg : ∀ j, k ≤ j → j < cnt → col (fin j).toNat ≠ 2
  lead : 0 < sp → ∃ l < n, L = l ∧ k < cnt ∧ fin k = l ∧ comp l = l ∧ col l ≠ 2

variable {n NE ef et rs ra fin cnt}

theorem scc_I2_init (col comp stk ptr : ℕ → ℤ) (L : ℤ)
    (hc : ∀ x < n, col x = 2) : SccI2 n NE ef et rs ra fin cnt col comp stk ptr cnt 0 L := by
  refine ⟨le_rfl, fun x hx => Or.inl (hc x hx), fun p hp => absurd hp (by omega),
    fun p hp => absurd hp (by omega), fun x hx h3 => by rw [hc x hx] at h3; norm_num at h3,
    fun x hx h3 => by rw [hc x hx] at h3; norm_num at h3,
    fun x hx h4 => by rw [hc x hx] at h4; norm_num at h4,
    fun x hx h2 => absurd (hc x hx) h2, fun x hx y hy h2 => absurd (hc x hx) h2,
    fun x hx h2 => absurd (hc x hx) h2, fun j hj1 hj2 => by omega, fun h => by omega⟩

theorem scc_I2_final (hF : SccFin n NE ef et fin cnt) {col comp stk ptr : ℕ → ℤ} {L : ℤ}
    (h : SccI2 n NE ef et rs ra fin cnt col comp stk ptr 0 0 L) : ∀ x < n, col x ≠ 2 := by
  intro x hx
  obtain ⟨q, hq, e⟩ := hF.all x hx
  have := h.fin_asg q (Nat.zero_le _) hq
  rwa [e, Int.toNat_natCast] at this

def SccMono2 (col col' : ℕ → ℤ) : Prop := ∀ z, col' z = col z ∨ (col z = 2 ∧ col' z = 3)

theorem scc_mono2_ne {col col' : ℕ → ℤ} (h : SccMono2 col col') {z : ℕ} (hz : col z ≠ 2) :
    col' z = col z := by
  rcases h z with h | h
  · exact h
  · exact absurd h.1 hz

theorem scc_mono2_ne' {col col' : ℕ → ℤ} (h : SccMono2 col col') {z : ℕ} (hz : col z ≠ 2) :
    col' z ≠ 2 := by rw [scc_mono2_ne h hz]; exact hz

section Steps2

variable {n NE : ℕ} {ef et : ℕ → ℕ} {rs ra fin : ℕ → ℤ} {cnt : ℕ}
variable (hin : SccCSR n NE et rs ra) (hef : ∀ i < NE, ef i < n) (het : ∀ i < NE, et i < n)
  (hF : SccFin n NE ef et fin cnt)
include hin hef het hF

theorem scc_I2_start {col comp stk ptr : ℕ → ℤ} {k : ℕ} {L : ℤ}
    (h : SccI2 n NE ef et rs ra fin cnt col comp stk ptr k 0 L) (hk : 0 < k) {x : ℕ}
    (hx : fin (k - 1) = x) (hc : col x = 2) :
    SccI2 n NE ef et rs ra fin cnt (fun l => if l = x then 3 else col l)
      (fun l => if l = x then (x : ℤ) else comp l) (fun l => if l = 0 then (x : ℤ) else stk l)
      (fun l => if l = x then rs x else ptr l) (k - 1) 1 x := by
  have hkc := h.k_le
  obtain ⟨b, hbn, eb⟩ := hF.ok (k - 1) (by omega)
  have hbx : b = x := by rw [hx] at eb; exact_mod_cast eb.symm
  subst hbx
  have hng : ∀ z < n, col z ≠ 3 := fun z hz h3 => by obtain ⟨p, hp, _⟩ := h.gray_stk z hz h3; omega
  have hm : SccMono2 col (fun l => if l = b then 3 else col l) := fun z => by
    by_cases hz : z = b
    · subst hz; right; simp [hc]
    · left; simp [hz]
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; by_cases hzb : z = b
    · simp [hzb]
    · simp only [hzb, if_false]; exact h.col3 z hz
  · intro p hp; exact ⟨b, hbn, by simp [show p = 0 by omega], by simp, by simp⟩
  · intro p hp q hq _; omega
  · intro z hz h3; by_cases hzb : z = b
    · exact ⟨0, by omega, by simp [hzb]⟩
    · simp only [hzb, if_false] at h3; exact absurd h3 (hng z hz)
  · intro z hz h3; by_cases hzb : z = b
    · subst hzb; simp only [if_true]
      exact ⟨le_rfl, scc_qs_mono hin (by omega) (by omega), fun j hj1 hj2 => by omega⟩
    · simp only [hzb, if_false] at h3; exact absurd h3 (hng z hz)
  · intro z hz h4 e he hete
    have hzb : z ≠ b := fun e => by rw [e] at h4; simp at h4
    simp only [hzb, if_false] at h4
    exact scc_mono2_ne' hm (h.done z hz h4 e he hete)
  · intro z hz h2; by_cases hzb : z = b
    · subst hzb; exact ⟨z, hbn, by simp, .refl, .refl⟩
    · simp only [hzb, if_false] at h2 ⊢; exact h.comp_ok z hz h2
  · intro z1 hz1 z2 hz2 h1 h2 r12 r21
    by_cases e1 : z1 = b <;> by_cases e2 : z2 = b
    · subst e1; subst e2; rfl
    · rw [e1] at r12 r21
      simp only [e2, if_false] at h2
      exact absurd hc (h.closed z2 hz2 h2 (Or.inl rfl) b hbn r21 r12)
    · rw [e2] at r12 r21
      simp only [e1, if_false] at h1
      exact absurd hc (h.closed z1 hz1 h1 (Or.inl rfl) b hbn r12 r21)
    · simp only [e1, e2, if_false] at h1 h2 ⊢; exact h.comp_eq z1 hz1 z2 hz2 h1 h2 r12 r21
  · intro z hz h2 hor y hy r1 r2
    rcases hor with hor | hor
    · omega
    · have hzb : z ≠ b := fun e => hor (by simp [e])
      simp only [hzb, if_false] at h2
      exact scc_mono2_ne' hm (h.closed z hz h2 (Or.inl rfl) y hy r1 r2)
  · intro j hj1 hj2
    by_cases hjk : j = k - 1
    · subst hjk; rw [hx]; simp
    · exact scc_mono2_ne' hm (h.fin_asg j (by omega) hj2)
  · intro _; exact ⟨b, hbn, rfl, by omega, hx, by simp, by simp⟩

theorem scc_I2_kskip {col comp stk ptr : ℕ → ℤ} {k : ℕ} {L : ℤ}
    (h : SccI2 n NE ef et rs ra fin cnt col comp stk ptr k 0 L) (hk : 0 < k) {x : ℕ}
    (hx : fin (k - 1) = x) (hc : col x ≠ 2) :
    SccI2 n NE ef et rs ra fin cnt col comp stk ptr (k - 1) 0 L := by
  refine ⟨by have := h.k_le; omega, h.col3, h.stk_ok, h.stk_inj, h.gray_stk, h.ptr_ok, h.done,
    h.comp_ok, h.comp_eq, h.closed, ?_, fun h' => by omega⟩
  intro j hj1 hj2
  by_cases hjk : j = k - 1
  · subst hjk; rw [hx]; simpa using hc
  · exact h.fin_asg j (by omega) hj2

theorem scc_I2_top {col comp stk ptr : ℕ → ℤ} {k sp : ℕ} {L : ℤ}
    (h : SccI2 n NE ef et rs ra fin cnt col comp stk ptr k sp L) (hsp : 0 < sp) :
    ∃ y < n, stk (sp - 1) = y ∧ col y = 3 ∧ ∃ p : ℕ, ptr y = p ∧ rs y ≤ p ∧ (p : ℤ) ≤ rs (y + 1) := by
  obtain ⟨y, hy, e, hc, _⟩ := h.stk_ok (sp - 1) (by omega)
  obtain ⟨h1, h2, _⟩ := h.ptr_ok y hy hc
  have h0 := scc_qs_nonneg hin (c := y) (by omega)
  exact ⟨y, hy, e, hc, (ptr y).toNat, by omega, by omega, by omega⟩

theorem scc_I2_push {col comp stk ptr : ℕ → ℤ} {k sp : ℕ} {L : ℤ}
    (h : SccI2 n NE ef et rs ra fin cnt col comp stk ptr k sp L) (hsp : 0 < sp) {y p : ℕ}
    (hy : stk (sp - 1) = y) (hp : ptr y = p) (hpq : (p : ℤ) < rs (y + 1))
    (hcz : col (ef (ra p).toNat) = 2) :
    SccI2 n NE ef et rs ra fin cnt (fun l => if l = ef (ra p).toNat then 3 else col l)
      (fun l => if l = ef (ra p).toNat then L else comp l)
      (fun l => if l = sp then ((ef (ra p).toNat : ℕ) : ℤ) else stk l)
      (fun l => if l = ef (ra p).toNat then rs (ef (ra p).toNat) else
        if l = y then (p + 1 : ℤ) else ptr l) k (sp + 1) L := by
  set z := ef (ra p).toNat with hz
  obtain ⟨y', hyn, e', hcy, hLy⟩ := h.stk_ok (sp - 1) (by omega)
  have hyy : y' = y := by rw [hy] at e'; exact_mod_cast e'.symm
  subst hyy
  obtain ⟨hp1, hp2, hp3⟩ := h.ptr_ok y' hyn hcy
  have hmem := scc_csr_mem hin hyn (j := p) (by rw [← hp]; exact hp1) hpq
  have hzn : z < n := hef _ hmem.1
  have hzy : z ≠ y' := fun e => by rw [e, hcy] at hcz; norm_num at hcz
  have hE : sccE NE ef et z y' := ⟨_, hmem.1, rfl, hmem.2⟩
  obtain ⟨l, hln, hLl, hkc, hfk, hcl, hcl2⟩ := h.lead hsp
  have hlz : l ≠ z := fun e => hcl2 (by rw [e, hcz])

  have hyl : Relation.ReflTransGen (sccE NE ef et) y' l := by
    obtain ⟨c, hc, ec, r1, _⟩ := h.comp_ok y' hyn (by rw [hcy]; norm_num)
    rw [hLy, hLl] at ec; have : c = l := by exact_mod_cast ec.symm
    rw [← this]; exact r1
  have hzl : Relation.ReflTransGen (sccE NE ef et) z l := Relation.ReflTransGen.head hE hyl
  have hlz' : Relation.ReflTransGen (sccE NE ef et) l z := by
    obtain ⟨w, hzw, hwz, p0, q0, hpq0, hq0, hfp, hfq⟩ := hF.key z hzn l hzl
    have hp0 : p0 = k := hF.inj p0 (by omega) k hkc (by rw [hfp, hfk])
    subst hp0
    have hwn : w < n := scc_rtg_lt het hzn hzw
    rcases Nat.eq_or_lt_of_le hpq0 with e | lt
    · subst e; rw [hfk] at hfq; have : w = l := by exact_mod_cast hfq.symm
      rw [← this]; exact hwz
    · have hw2 : col w ≠ 2 := by
        have := h.fin_asg q0 (by omega) hq0; rwa [hfq, Int.toNat_natCast] at this
      by_cases hcw : comp w = L
      · obtain ⟨c, hc, ec, _, r2⟩ := h.comp_ok w hwn hw2
        rw [hcw, hLl] at ec; have : c = l := by exact_mod_cast ec.symm
        rw [this] at r2; exact r2.trans hwz
      · exact absurd hcz (h.closed w hwn hw2 (Or.inr hcw) z hzn hwz hzw)
  have hm : SccMono2 col (fun l => if l = z then 3 else col l) := fun w => by
    by_cases hw : w = z
    · subst hw; right; simp [hcz]
    · left; simp [hw]
  have hstk : ∀ q < sp, stk q ≠ z := fun q hq' e => by
    obtain ⟨s, hs, e2, hcs, _⟩ := h.stk_ok q hq'
    rw [e2] at e; have : s = z := by exact_mod_cast e
    rw [this, hcz] at hcs; norm_num at hcs
  refine ⟨h.k_le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw; by_cases hwz : w = z
    · simp [hwz]
    · simp only [hwz, if_false]; exact h.col3 w hw
  · intro q hq'
    by_cases hqs : q = sp
    · exact ⟨z, hzn, by simp [hqs], by simp, by simp⟩
    · obtain ⟨s, hs, e2, hcs, hcs'⟩ := h.stk_ok q (by omega)
      have hsz : s ≠ z := fun e => hstk q (by omega) (by rw [e2, e])
      exact ⟨s, hs, by simp [hqs, e2], by simp [hsz, hcs], by simp [hsz, hcs']⟩
  · intro q hq' r hr e
    by_cases hqs : q = sp <;> by_cases hrs : r = sp
    · omega
    · simp only [hqs, hrs, if_true, if_false] at e; exact absurd e.symm (hstk r (by omega))
    · simp only [hqs, hrs, if_true, if_false] at e; exact absurd e (hstk q (by omega))
    · simp only [hqs, hrs, if_false] at e; exact h.stk_inj q (by omega) r (by omega) e
  · intro w hw h3
    by_cases hwz : w = z
    · exact ⟨sp, by omega, by simp [hwz]⟩
    · simp only [hwz, if_false] at h3
      obtain ⟨q, hq', e⟩ := h.gray_stk w hw h3
      exact ⟨q, by omega, by simp [show q ≠ sp by omega, e]⟩
  · intro w hw h3
    by_cases hwz : w = z
    · subst hwz; simp only [if_true]
      exact ⟨le_rfl, scc_qs_mono hin (by omega) (by omega), fun j hj1 hj2 => by omega⟩
    · simp only [hwz, if_false] at h3 ⊢
      by_cases hwy : w = y'
      · subst hwy; simp only [if_true]
        refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
        by_cases hjp : j = p
        · subst hjp; rw [if_pos hz.symm]; norm_num
        · exact scc_mono2_ne' hm (hp3 j hj1 (by omega))
      · simp only [hwy, if_false]
        obtain ⟨a1, a2, a3⟩ := h.ptr_ok w hw h3
        exact ⟨a1, a2, fun j hj1 hj2 => scc_mono2_ne' hm (a3 j hj1 hj2)⟩
  · intro w hw h4 e he hete
    have hwz : w ≠ z := fun e => by rw [e] at h4; simp at h4
    simp only [hwz, if_false] at h4
    exact scc_mono2_ne' hm (h.done w hw h4 e he hete)
  · intro w hw h2
    by_cases hwz : w = z
    · subst hwz; exact ⟨l, hln, by simp [hLl], hzl, hlz'⟩
    · simp only [hwz, if_false] at h2 ⊢; exact h.comp_ok w hw h2
  · have hcompL : ∀ b < n, col b ≠ 2 → Relation.ReflTransGen (sccE NE ef et) b z →
        Relation.ReflTransGen (sccE NE ef et) z b → comp b = L := by
      intro b hb hb2 r1 r2
      rw [h.comp_eq b hb l hln hb2 hcl2 (r1.trans hzl) (hlz'.trans r2), hcl, hLl]
    intro z1 hz1 z2 hz2 h1 h2 r12 r21
    by_cases e1 : z1 = z <;> by_cases e2 : z2 = z
    · rw [e1, e2]
    · simp only [e2, if_false] at h2
      simp only [e1, e2, if_true, if_false]
      exact (hcompL z2 hz2 h2 (e1 ▸ r21) (e1 ▸ r12)).symm
    · simp only [e1, if_false] at h1
      simp only [e1, e2, if_true, if_false]
      exact hcompL z1 hz1 h1 (e2 ▸ r12) (e2 ▸ r21)
    · simp only [e1, e2, if_false] at h1 h2 ⊢; exact h.comp_eq z1 hz1 z2 hz2 h1 h2 r12 r21
  · intro w hw h2 hor b hb r1 r2
    rcases hor with hor | hor
    · omega
    · have hwz : w ≠ z := fun e => hor (by simp [e])
      simp only [hwz, if_false] at h2 hor
      exact scc_mono2_ne' hm (h.closed w hw h2 (Or.inr hor) b hb r1 r2)
  · intro j hj1 hj2; exact scc_mono2_ne' hm (h.fin_asg j hj1 hj2)
  · intro _; exact ⟨l, hln, hLl, hkc, hfk, by simp [hlz, hcl], by simp [hlz, hcl2]⟩

theorem scc_I2_skip {col comp stk ptr : ℕ → ℤ} {k sp : ℕ} {L : ℤ}
    (h : SccI2 n NE ef et rs ra fin cnt col comp stk ptr k sp L) (hsp : 0 < sp) {y p : ℕ}
    (hy : stk (sp - 1) = y) (hp : ptr y = p) (hpq : (p : ℤ) < rs (y + 1))
    (hcz : col (ef (ra p).toNat) ≠ 2) :
    SccI2 n NE ef et rs ra fin cnt col comp stk (fun l => if l = y then (p + 1 : ℤ) else ptr l)
      k sp L := by
  obtain ⟨y', hyn, e', hcy, _⟩ := h.stk_ok (sp - 1) (by omega)
  have hyy : y' = y := by rw [hy] at e'; exact_mod_cast e'.symm
  subst hyy
  refine ⟨h.k_le, h.col3, h.stk_ok, h.stk_inj, h.gray_stk, ?_, h.done, h.comp_ok, h.comp_eq,
    h.closed, h.fin_asg, h.lead⟩
  intro w hw h3
  by_cases hwy : w = y'
  · subst hwy; simp only [if_true]
    obtain ⟨a1, a2, a3⟩ := h.ptr_ok w hw h3
    refine ⟨by omega, by omega, fun j hj1 hj2 => ?_⟩
    by_cases hjp : j = p
    · subst hjp; exact hcz
    · exact a3 j hj1 (by omega)
  · simp only [hwy, if_false]; exact h.ptr_ok w hw h3

theorem scc_I2_pop {col comp stk ptr : ℕ → ℤ} {k sp : ℕ} {L : ℤ}
    (h : SccI2 n NE ef et rs ra fin cnt col comp stk ptr k sp L) (hsp : 0 < sp) {y p : ℕ}
    (hy : stk (sp - 1) = y) (hp : ptr y = p) (hpq : rs (y + 1) ≤ p) :
    SccI2 n NE ef et rs ra fin cnt (fun l => if l = y then 4 else col l) comp stk ptr k (sp - 1) L := by
  obtain ⟨y', hyn, e', hcy, hLy⟩ := h.stk_ok (sp - 1) (by omega)
  have hyy : y' = y := by rw [hy] at e'; exact_mod_cast e'.symm
  subst hyy
  obtain ⟨hp1, hp2, hp3⟩ := h.ptr_ok y' hyn hcy
  have hyall : ∀ e < NE, et e = y' → col (ef e) ≠ 2 := by
    intro e he hete
    obtain ⟨j, hj1, hj2, hj3⟩ := scc_csr_cover hin he
    rw [hete] at hj1 hj2
    have := hp3 j hj1 (by omega)
    rwa [hj3] at this
  set col' : ℕ → ℤ := fun l => if l = y' then 4 else col l with hcol'
  have hne : ∀ z, col' z ≠ 2 ↔ col z ≠ 2 := fun z => by
    by_cases hzy : z = y' <;> simp [hcol', hzy, hcy]
  have hc'y : col' y' = 4 := by simp [hcol']
  have hc'o : ∀ z, z ≠ y' → col' z = col z := fun z hz => by simp [hcol', hz]
  have hstk : ∀ q < sp - 1, stk q ≠ y' := fun q hq' e =>
    absurd (h.stk_inj q (by omega) (sp - 1) (by omega) (by rw [e, hy])) (by omega)
  obtain ⟨l, hln, hLl, hkc, hfk, hcl, hcl2⟩ := h.lead hsp

  have hgray' : ∀ z < n, col' z = 3 → ∃ q < sp - 1, stk q = z := by
    intro z hz h3
    have hzy : z ≠ y' := fun e => by rw [e, hc'y] at h3; norm_num at h3
    rw [hc'o z hzy] at h3
    obtain ⟨q, hq', e⟩ := h.gray_stk z hz h3
    have : q ≠ sp - 1 := fun eq => hzy (by rw [eq, hy] at e; exact_mod_cast e.symm)
    exact ⟨q, by omega, e⟩
  have hdone' : ∀ z < n, col' z = 4 → ∀ e < NE, et e = z → col' (ef e) ≠ 2 := by
    intro z hz h4 e he hete
    rw [hne]
    by_cases hzy : z = y'
    · subst hzy; exact hyall e he hete
    · rw [hc'o z hzy] at h4; exact h.done z hz h4 e he hete
  refine ⟨h.k_le, ?_, ?_, fun q hq' r hr e => h.stk_inj q (by omega) r (by omega) e, hgray', ?_,
    hdone', ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz; by_cases hzy : z = y'
    · simp [hcol', hzy]
    · rw [hc'o z hzy]; exact h.col3 z hz
  · intro q hq'
    obtain ⟨s, hs, e, hcs, hcs'⟩ := h.stk_ok q (by omega)
    have hsy : s ≠ y' := fun es => hstk q hq' (by rw [e, es])
    exact ⟨s, hs, e, by rw [hc'o s hsy, hcs], hcs'⟩
  · intro z hz h3
    have hzy : z ≠ y' := fun e => by rw [e, hc'y] at h3; norm_num at h3
    rw [hc'o z hzy] at h3
    obtain ⟨a1, a2, a3⟩ := h.ptr_ok z hz h3
    exact ⟨a1, a2, fun j hj1 hj2 => (hne _).2 (a3 j hj1 hj2)⟩
  · intro z hz h2; exact h.comp_ok z hz ((hne z).1 h2)
  · intro z1 hz1 z2 hz2 h1 h2; exact h.comp_eq z1 hz1 z2 hz2 ((hne z1).1 h1) ((hne z2).1 h2)
  · intro a ha ha2 hor b hb r1 r2
    by_cases hca : comp a = L
    · rcases hor with hor | hor
      ·
        have hla : Relation.ReflTransGen (sccE NE ef et) l a := by
          obtain ⟨c, hc, ec, _, r⟩ := h.comp_ok a ha ((hne a).1 ha2)
          rw [hca, hLl] at ec; have : c = l := by exact_mod_cast ec.symm
          rw [← this]; exact r
        let S : ℕ → Prop := fun w => w < n ∧ col' w ≠ 2 ∧ comp w = L
        have hS : ∀ w1 w2, sccE NE ef et w1 w2 → S w2 → Relation.ReflTransGen (sccE NE ef et) a w1 →
            S w1 := by
          rintro w1 w2 ⟨e, he, hefe, hete⟩ ⟨hw2, hw2c, hw2L⟩ haw1
          have hw1n : w1 < n := hefe ▸ hef e he
          have h4 : col' w2 = 4 := by
            rcases h.col3 w2 hw2 with c2 | c3 | c4
            · by_cases hwy : w2 = y'
              · rw [hwy]; exact hc'y
              · exact absurd (by rw [hc'o w2 hwy, c2]) hw2c
            · by_cases hwy : w2 = y'
              · rw [hwy]; exact hc'y
              · obtain ⟨q, hq', _⟩ := hgray' w2 hw2 (by rw [hc'o w2 hwy, c3]); omega
            · by_cases hwy : w2 = y'
              · rw [hwy]; exact hc'y
              · rw [hc'o w2 hwy, c4]
          have hw1c : col' w1 ≠ 2 := hefe ▸ hdone' w2 hw2 h4 e he hete
          refine ⟨hw1n, hw1c, ?_⟩
          have hw2l : Relation.ReflTransGen (sccE NE ef et) w2 l := by
            obtain ⟨c, hc, ec, r, _⟩ := h.comp_ok w2 hw2 ((hne w2).1 hw2c)
            rw [hw2L, hLl] at ec; have : c = l := by exact_mod_cast ec.symm
            rw [← this]; exact r
          rw [h.comp_eq w1 hw1n w2 hw2 ((hne w1).1 hw1c) ((hne w2).1 hw2c)
            (Relation.ReflTransGen.single ⟨e, he, hefe, hete⟩) ((hw2l.trans hla).trans haw1), hw2L]
        exact (scc_back S hS ⟨ha, ha2, hca⟩ b r2 r1).2.1
      · exact absurd hca hor
    · exact (hne b).2 (h.closed a ha ((hne a).1 ha2) (Or.inr hca) b hb r1 r2)
  · intro j hj1 hj2; exact (hne _).2 (h.fin_asg j hj1 hj2)
  · intro _; exact ⟨l, hln, hLl, hkc, hfk, hcl, (hne l).2 hcl2⟩

end Steps2
end Phase2

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def sccW2 (rs col ptr : ℕ → ℤ) (x : ℕ) : ℕ :=
  if col x = 2 then 2 + sccDeg rs x else if col x = 3 then 1 + (rs (x + 1) - ptr x).toNat else 0

def sccPhi2 (n : ℕ) (rs col ptr : ℕ → ℤ) (k : ℕ) : ℕ :=
  k + ∑ x ∈ Finset.range n, sccW2 rs col ptr x

section Pot2

variable {n : ℕ} {rs : ℕ → ℤ}

theorem scc_phi2_start {col ptr : ℕ → ℤ} {k x : ℕ} (hk : 0 < k) (hx : x < n) (hc : col x = 2) :
    sccPhi2 n rs (fun l => if l = x then 3 else col l) (fun l => if l = x then rs x else ptr l)
      (k - 1) + 1 ≤ sccPhi2 n rs col ptr k := by
  unfold sccPhi2
  have := scc_sum_upd n x (sccW2 rs col ptr)
    (sccW2 rs (fun l => if l = x then 3 else col l) (fun l => if l = x then rs x else ptr l)) hx
    (fun z hz => by simp [sccW2, hz])
  have h1 : sccW2 rs col ptr x = 2 + sccDeg rs x := by simp [sccW2, hc]
  have h2 : sccW2 rs (fun l => if l = x then 3 else col l) (fun l => if l = x then rs x else ptr l) x
      = 1 + sccDeg rs x := by simp [sccW2, sccDeg]
  omega

theorem scc_phi2_kskip {col ptr : ℕ → ℤ} {k : ℕ} (hk : 0 < k) :
    sccPhi2 n rs col ptr (k - 1) + 1 ≤ sccPhi2 n rs col ptr k := by
  unfold sccPhi2; omega

theorem scc_phi2_push {col ptr : ℕ → ℤ} {k y z p : ℕ} (hy : y < n) (hz : z < n) (hzy : z ≠ y)
    (hcy : col y = 3) (hcz : col z = 2) (hp : ptr y = p) (hpq : (p : ℤ) < rs (y + 1)) :
    sccPhi2 n rs (fun l => if l = z then 3 else col l)
      (fun l => if l = z then rs z else if l = y then (p + 1 : ℤ) else ptr l) k + 1 ≤
      sccPhi2 n rs col ptr k := by
  unfold sccPhi2
  set ptr' : ℕ → ℤ := fun l => if l = z then rs z else if l = y then (p + 1 : ℤ) else ptr l
  have e1 := scc_sum_upd n y (sccW2 rs col ptr) (sccW2 rs col ptr') hy (fun w hw => by
    by_cases hwz : w = z
    · subst hwz; simp [sccW2, hcz]
    · simp [sccW2, ptr', hw, hwz])
  have e2 := scc_sum_upd n z (sccW2 rs col ptr') (sccW2 rs (fun l => if l = z then 3 else col l) ptr')
    hz (fun w hw => by simp [sccW2, hw])
  have h1 : sccW2 rs col ptr y = 1 + (rs (y + 1) - p).toNat := by simp [sccW2, hcy, hp]
  have h2 : sccW2 rs col ptr' y = 1 + (rs (y + 1) - (p + 1)).toNat := by
    simp [sccW2, hcy, ptr', hzy.symm]
  have h3 : sccW2 rs col ptr' z = 2 + sccDeg rs z := by simp [sccW2, hcz]
  have h4 : sccW2 rs (fun l => if l = z then 3 else col l) ptr' z = 1 + sccDeg rs z := by
    simp [sccW2, ptr', sccDeg]
  have h5 : (rs (y + 1) - p).toNat = (rs (y + 1) - (p + 1)).toNat + 1 := by omega
  omega

theorem scc_phi2_skip {col ptr : ℕ → ℤ} {k y p : ℕ} (hy : y < n)
    (hcy : col y = 3) (hp : ptr y = p) (hpq : (p : ℤ) < rs (y + 1)) :
    sccPhi2 n rs col (fun l => if l = y then (p + 1 : ℤ) else ptr l) k + 1 ≤
      sccPhi2 n rs col ptr k := by
  unfold sccPhi2
  have e1 := scc_sum_upd n y (sccW2 rs col ptr)
    (sccW2 rs col (fun l => if l = y then (p + 1 : ℤ) else ptr l)) hy (fun w hw => by
    simp [sccW2, hw])
  have h1 : sccW2 rs col ptr y = 1 + (rs (y + 1) - p).toNat := by simp [sccW2, hcy, hp]
  have h2 : sccW2 rs col (fun l => if l = y then (p + 1 : ℤ) else ptr l) y =
      1 + (rs (y + 1) - (p + 1)).toNat := by simp [sccW2, hcy]
  have h5 : (rs (y + 1) - p).toNat = (rs (y + 1) - (p + 1)).toNat + 1 := by omega
  omega

theorem scc_phi2_pop {col ptr : ℕ → ℤ} {k y p : ℕ} (hy : y < n)
    (hcy : col y = 3) (hp : ptr y = p) (hpq : rs (y + 1) ≤ p) :
    sccPhi2 n rs (fun l => if l = y then 4 else col l) ptr k + 1 ≤ sccPhi2 n rs col ptr k := by
  unfold sccPhi2
  have e1 := scc_sum_upd n y (sccW2 rs col ptr) (sccW2 rs (fun l => if l = y then 4 else col l) ptr)
    hy (fun w hw => by simp [sccW2, hw])
  have h1 : sccW2 rs col ptr y = 1 := by simp [sccW2, hcy, hp]; omega
  have h2 : sccW2 rs (fun l => if l = y then 4 else col l) ptr y = 0 := by simp [sccW2]
  omega

end Pot2

theorem scc_I2_sp_le {n NE : ℕ} {ef et : ℕ → ℕ} {rs ra fin : ℕ → ℤ} {cnt : ℕ}
    {col comp stk ptr : ℕ → ℤ} {k sp : ℕ} {L : ℤ}
    (h : SccI2 n NE ef et rs ra fin cnt col comp stk ptr k sp L) : sp ≤ n := by
  refine scc_inj_le sp n (fun p => (stk p).toNat) (fun p hp => ?_) (fun p hp q hq e => ?_)
  · obtain ⟨s, hs, e, _⟩ := h.stk_ok p hp; simp only [e, Int.toNat_natCast]; exact hs
  · obtain ⟨s, hs, e1, _⟩ := h.stk_ok p hp
    obtain ⟨s', hs', e2, _⟩ := h.stk_ok q hq
    simp only [e1, e2, Int.toNat_natCast] at e
    exact h.stk_inj p hp q hq (by rw [e1, e2, e])

def SccInv2 (n NE : ℕ) (ef et : ℕ → ℕ) (A0 : ISt) (fin : ℕ → ℤ) (cnt : ℕ) (A : ISt) : Prop :=
  ∃ k sp : ℕ, ∃ L : ℤ, A.v sccI = k ∧ A.v sccSP = sp ∧ A.v sccL = L ∧
    A.v sccC = 0 - (k : ℤ) - sp ∧ sccFrm A0 A ∧ (∀ l, A.a aFin l = fin l) ∧
    SccI2 n NE ef et (A0.a aRS) (A0.a aRA) fin cnt (A.a aCol) (A.a aComp) (A.a aStk) (A.a aPtr) k sp L

def sccMu2 (n : ℕ) (A0 A : ISt) : ℕ :=
  800 * sccPhi2 n (A0.a aRS) (A.a aCol) (A.a aPtr) (A.v sccI).toNat

section Loop2

variable {K n NE : ℕ} {ef et : ℕ → ℕ} {A0 : ISt} {fin : ℕ → ℤ} {cnt : ℕ}

theorem scc_step2 (A : ISt) {k k' sp' : ℕ} {L' : ℤ} {fc fm fs fp : ℕ → ℤ}
    (hAk : A.v sccI = k) (hfr : sccFrm A0 A) (hfin : ∀ l, A.a aFin l = fin l)
    (hw : wp K sccBody2 (fun B => sccPost2 A B k' sp' L' fc fm fs fp) A)
    (hI : SccI2 n NE ef et (A0.a aRS) (A0.a aRA) fin cnt fc fm fs fp k' sp' L')
    (hphi : sccPhi2 n (A0.a aRS) fc fp k' + 1 ≤ sccPhi2 n (A0.a aRS) (A.a aCol) (A.a aPtr) k) :
    IRuns K sccBody2 A 400 (fun B => SccInv2 n NE ef et A0 fin cnt B ∧
      sccMu2 n A0 B + 400 + 5 ≤ sccMu2 n A0 A) := by
  refine (wp_ok _ _ _ hw).mono scc_wcost2 (fun B hB => ?_)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hB
  have e6 : B.a aCol = fc := funext b6
  have e7 : B.a aComp = fm := funext b7
  have e8 : B.a aStk = fs := funext b8
  have e9 : B.a aPtr = fp := funext b9
  refine ⟨⟨k', sp', L', b1, b2, b3, b4, scc_frm_trans hfr b5, fun l => (b10 l).trans (hfin l), ?_⟩, ?_⟩
  · rw [e6, e7, e8, e9]; exact hI
  · unfold sccMu2; rw [b1, hAk, e6, e9]; simp only [Int.toNat_natCast]; omega

theorem scc_loop2 (hc : SccCtx K n NE ef et A0) (hF : SccFin n NE ef et fin cnt) :
    ∀ A, SccInv2 n NE ef et A0 fin cnt A → IRuns K (.loop sccC sccBody2) A (sccMu2 n A0 A + 5)
      (fun B => SccInv2 n NE ef et A0 fin cnt B ∧ ¬ B.v sccC < 0) := by
  refine iloop_pot sccC sccBody2 (SccInv2 n NE ef et A0 fin cnt) (sccMu2 n A0) ?_
  intro A hInv hneg
  obtain ⟨k, sp, L, hk, hsp, hL, hC, hfr, hfin, hI⟩ := hInv
  refine ⟨400, ?_⟩
  have hR := hc.room
  unfold Room at hR
  have hone : A.v vONE = 1 := by rw [scc_frm_v hfr vONE (by decide), hc.vone]
  have rsA : ∀ l, A.a aRS l = A0.a aRS l := scc_frm_in hfr aRS (by decide)
  have raA : ∀ l, A.a aRA l = A0.a aRA l := scc_frm_in hfr aRA (by decide)
  have efA : ∀ l, A.a aEF l = A0.a aEF l := scc_frm_in hfr aEF (by decide)
  have hspn := scc_I2_sp_le hI
  have hkc := hI.k_le
  have hcn := hF.cnt_le
  have hNE : ∀ c ≤ n, 0 ≤ A0.a aRS c ∧ A0.a aRS c ≤ NE := fun c hc' =>
    ⟨scc_qs_nonneg hc.inn hc', scc_qs_le hc.inn hc'⟩
  rcases Nat.eq_zero_or_pos sp with hsp0 | hsp0
  · subst hsp0
    have hsp' : A.v sccSP = 0 := by simpa using hsp
    have hk0 : 0 < k := by rw [hC] at hneg; push_cast at hneg; omega
    obtain ⟨x, hxn, hx⟩ := hF.ok (k - 1) (by omega)
    have hxA : A.a aFin (k - 1) = x := by rw [hfin]; exact hx
    rcases hI.col3 x hxn with h2 | h3 | h4
    · have hr := hNE x hxn.le
      have hw := scc_b2_start K (4 * (n + NE) + 8) A k x (A0.a aRS x).toNat hR (by omega)
        (by omega) (by omega) hk hsp' hone hk0 hxA h2 (by rw [rsA]; omega)
      rw [Int.toNat_of_nonneg hr.1] at hw
      exact scc_step2 A hk hfr hfin hw
        (scc_I2_start hc.inn hc.ef_lt hc.et_lt hF hI hk0 hx h2) (scc_phi2_start hk0 hxn h2)
    · exact scc_step2 A hk hfr hfin
        (scc_b2_kskip K (4 * (n + NE) + 8) A k x L _ hR (by omega) (by omega) hk hsp' hone hk0 hL
          hxA rfl (by omega) (by omega))
        (scc_I2_kskip hc.inn hc.ef_lt hc.et_lt hF hI hk0 hx (by omega)) (scc_phi2_kskip hk0)
    · exact scc_step2 A hk hfr hfin
        (scc_b2_kskip K (4 * (n + NE) + 8) A k x L _ hR (by omega) (by omega) hk hsp' hone hk0 hL
          hxA rfl (by omega) (by omega))
        (scc_I2_kskip hc.inn hc.ef_lt hc.et_lt hF hI hk0 hx (by omega)) (scc_phi2_kskip hk0)
  · obtain ⟨y, hyn, hy, hcy, p, hp, hp1, hp2⟩ := scc_I2_top hc.inn hc.ef_lt hc.et_lt hF hI hsp0
    have hr1 := hNE (y + 1) (by omega)
    by_cases hpq : (p : ℤ) < A0.a aRS (y + 1)
    · have hmem := scc_csr_mem hc.inn hyn (j := p) (by omega) hpq
      have hzn := hc.ef_lt _ hmem.1
      have hraM : A0.a aRA p ≤ ((4 * (n + NE) + 8 : ℕ) : ℤ) := by
        have := hmem.1; push_cast; omega
      have hz : A.a aEF (A0.a aRA p).toNat = ((ef (A0.a aRA p).toNat : ℕ) : ℤ) := by
        rw [efA, hc.ef_eq _ hmem.1]
      rcases hI.col3 _ hzn with h2 | h3 | h4
      · have hrz := hNE (ef (A0.a aRA p).toNat) hzn.le
        have hw := scc_b2_push K (4 * (n + NE) + 8) A k sp y p (A0.a aRS (y + 1)).toNat
          (ef (A0.a aRA p).toNat) (A0.a aRS (ef (A0.a aRA p).toNat)).toNat (A0.a aRA p) L hR
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hraM hk hsp hone hL hsp0
          hy hp (by rw [rsA]; omega) (by omega) (raA p) hz h2 (by rw [rsA]; omega)
        rw [Int.toNat_of_nonneg hrz.1] at hw
        have hzy : ef (A0.a aRA p).toNat ≠ y := fun e => by rw [e, hcy] at h2; norm_num at h2
        exact scc_step2 A hk hfr hfin hw (scc_I2_push hc.inn hc.ef_lt hc.et_lt hF hI hsp0 hy hp hpq h2)
          (scc_phi2_push hyn hzn hzy hcy h2 hp hpq)
      · exact scc_step2 A hk hfr hfin
          (scc_b2_skip K (4 * (n + NE) + 8) A k sp y p (A0.a aRS (y + 1)).toNat
            (ef (A0.a aRA p).toNat) (A0.a aRA p) L _ hR (by omega) (by omega) (by omega) (by omega)
            (by omega) hraM hk hsp hone hL hsp0 hy hp (by rw [rsA]; omega) (by omega) (raA p) hz rfl
            (by omega) (by omega))
          (scc_I2_skip hc.inn hc.ef_lt hc.et_lt hF hI hsp0 hy hp hpq (by omega))
          (scc_phi2_skip hyn hcy hp hpq)
      · exact scc_step2 A hk hfr hfin
          (scc_b2_skip K (4 * (n + NE) + 8) A k sp y p (A0.a aRS (y + 1)).toNat
            (ef (A0.a aRA p).toNat) (A0.a aRA p) L _ hR (by omega) (by omega) (by omega) (by omega)
            (by omega) hraM hk hsp hone hL hsp0 hy hp (by rw [rsA]; omega) (by omega) (raA p) hz rfl
            (by omega) (by omega))
          (scc_I2_skip hc.inn hc.ef_lt hc.et_lt hF hI hsp0 hy hp hpq (by omega))
          (scc_phi2_skip hyn hcy hp hpq)
    · have hpq' : A0.a aRS (y + 1) ≤ p := by omega
      exact scc_step2 A hk hfr hfin
        (scc_b2_pop K (4 * (n + NE) + 8) A k sp y p (A0.a aRS (y + 1)).toNat L hR (by omega)
          (by omega) (by omega) (by omega) (by omega) hk hsp hone hL hsp0 hy hp (by rw [rsA]; omega)
          (by omega))
        (scc_I2_pop hc.inn hc.ef_lt hc.et_lt hF hI hsp0 hy hp hpq') (scc_phi2_pop hyn hcy hp hpq')

end Loop2

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem scc_wp_seqs {K : ℕ} (pre post : List HS) (A : ISt) (c : ℕ) (Q : ISt → Prop)
    (h : wp K (seqs pre) (fun B => IRuns K (seqs post) B c Q) A) :
    IRuns K (seqs (pre ++ post)) A (wcost (seqs pre) + c) Q := by
  induction pre generalizing A with
  | nil => simpa [seqs, wp, wcost] using h
  | cons s r ih =>
    simp only [seqs, wp] at h
    simp only [List.cons_append, seqs, wcost]
    rw [Nat.add_assoc]
    exact IRuns.seq (wp_ok s _ A h) (fun A1 h1 => ih A1 h1)

theorem scc_seqs_one {K : ℕ} (s : HS) (A : ISt) (c : ℕ) (Q : ISt → Prop) (h : IRuns K s A c Q) :
    IRuns K (seqs [s]) A c Q := by
  have := IRuns.seqs_cons (r := []) (c2 := 0) h (fun A1 h1 => (IRuns.seqs_nil A1).mono le_rfl
    (fun B e => e ▸ h1))
  simpa using this

theorem scc_frm_setv (A : ISt) (x : Fin NV) (hx : 8 ≤ x.val ∧ x.val < 20) (w : ℤ) :
    sccFrm A (A.setv x w) := by
  refine ⟨rfl, fun z hz => ?_, fun t l _ _ _ _ _ => rfl⟩
  have : z ≠ x := fun e => by subst e; omega
  simp [this]

section Init

variable {K n NE : ℕ} {ef et : ℕ → ℕ} {A0 : ISt}

theorem scc_init_runs (hc : SccCtx K n NE ef et A0) :
    IRuns K sccInit A0 (n * (32 + 7) + 10) (fun B => sccFrm A0 B ∧ ∀ x < n, B.a aCol x = 0) := by
  have hR := hc.room
  unfold Room at hR
  refine ifor_runs_le (K := K) sccI sccC vN vONE (by decide) (by decide) (by decide) _ n 32
    (fun k B => sccFrm A0 B ∧ ∀ x < k, B.a aCol x = 0) A0 hc.vn hc.vone (by decide) (by decide)
    (by omega) ?_ ⟨scc_frm_refl _, fun x hx => absurd hx (by omega)⟩ ?_
  · intro k B w hB
    exact ⟨⟨scc_frm_trans hB.1 (scc_frm_setv B sccI (by decide) w), hB.2⟩,
      ⟨scc_frm_trans hB.1 (scc_frm_setv B sccC (by decide) w), hB.2⟩⟩
  · intro k hk B hB hi hcc hone
    refine (wp_ok _ _ _ ?_).mono (by decide) (fun B' h => h)
    simp only [seqs, wp, ISt.setv_v, ISt.setv_a, ISt.seta_a, ISt.seta_v, sccZ, sccI, sccC, vONE,
      aCol, IWin] at hi hcc hone ⊢
    simp [hi, hcc, hone]
    refine ⟨by omega, ?_, fun x hx hxk => hB.2 x (by omega)⟩
    refine scc_frm_trans hB.1 (scc_frm_trans (scc_frm_setv B sccZ (by decide) 0) ?_)
    refine ⟨rfl, fun z hz => rfl, fun t l h1 h2 h3 h4 h5 => ?_⟩
    simp only [aCol] at h2
    simp [h2]

theorem scc_phase1_runs (hc : SccCtx K n NE ef et A0) (A1 : ISt) (hfr : sccFrm A0 A1)
    (hcol : ∀ x < n, A1.a aCol x = 0) :
    IRuns K sccPhase1 A1 (800 * (3 * n + NE) + 40) (fun B => ∃ cnt : ℕ, sccFrm A0 B ∧
      B.v sccSP = 0 ∧ SccFin n NE ef et (B.a aFin) cnt ∧ B.v sccCNT = cnt ∧
      ∀ x < n, B.a aCol x = 2) := by
  have hR := hc.room
  unfold Room at hR
  have hn : A1.v vN = n := by rw [scc_frm_v hfr vN (by decide), hc.vn]
  set pre : List HS := [.setc sccI 0, .setc sccSP 0, .setc sccCNT 0, .sub sccC sccI vN,
    .sub sccC sccC sccSP] with hpre
  have e : sccPhase1 = seqs (pre ++ [.loop sccC sccBody1]) := rfl
  have hw : wcost (seqs pre) ≤ 35 := by rw [hpre]; decide
  rw [e]
  refine (scc_wp_seqs pre _ A1 _ _ ?_).mono (c := wcost (seqs pre) + (800 * (3 * n + NE) + 5))
    (by omega) (fun B h => h)
  rw [hpre]
  simp only [seqs, wp, ISt.setv_v, ISt.setv_a, sccI, sccSP, sccCNT, sccC, vN]
  simp only [vN] at hn
  simp only [hn]
  refine ⟨by simp, by simp, by simp, by simp; omega, by simp; omega, ?_⟩
  apply scc_seqs_one
  set A2 := ((((A1.setv 8 0).setv 9 0).setv 10 0).setv 16 (0 - n)).setv 16 (0 - n - 0) with hA2
  have hfr2 : sccFrm A0 A2 := by
    refine scc_frm_trans hfr ?_
    refine scc_frm_trans (scc_frm_setv _ 8 (by decide) _) (scc_frm_trans (scc_frm_setv _ 9 (by decide) _)
      (scc_frm_trans (scc_frm_setv _ 10 (by decide) _) (scc_frm_trans (scc_frm_setv _ 16 (by decide) _)
      (scc_frm_setv _ 16 (by decide) _))))
  have hI : SccInv1 n NE ef et A0 A2 := by
    refine ⟨0, 0, 0, by simp [hA2, sccI], by simp [hA2, sccSP], by simp [hA2, sccCNT],
      by simp [hA2, sccC], hfr2, ?_⟩
    exact scc_I1_init _ _ _ _ (fun x hx => by simpa [hA2] using hcol x hx)
  have hmu : sccMu1 n A0 A2 = 800 * (3 * n + NE) := by
    unfold sccMu1 sccPhi1
    have : ∀ x ∈ Finset.range n, sccW1 (A0.a aQS) (A2.a aCol) (A2.a aPtr) x = 2 + sccDeg (A0.a aQS) x := by
      intro x hx; rw [Finset.mem_range] at hx
      simp [sccW1, hA2, hcol x hx]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, scc_deg_sum hc.out]
    simp [hA2, sccI]; ring
  refine ((scc_loop1 hc A2 hI).mono (by rw [hmu]) (fun B hB => ?_))
  obtain ⟨⟨i, sp, cnt, hi, hsp, hcnt, hC, hfrB, hIB⟩, hneg⟩ := hB
  have hin := hIB.i_le
  have hi' : i = n := by rw [hC] at hneg; omega
  have hsp' : sp = 0 := by rw [hC] at hneg; omega
  subst hi'; subst hsp'
  obtain ⟨hF, hcolB⟩ := scc_I1_final hc.et_lt hIB
  exact ⟨cnt, hfrB, by simp only [sccSP] at hsp; rw [hsp]; simp, hF, hcnt, hcolB⟩

theorem scc_phase2_runs (hc : SccCtx K n NE ef et A0) (A2 : ISt) (cnt : ℕ) (hfr : sccFrm A0 A2)
    (hsp : A2.v sccSP = 0) (hcnt : A2.v sccCNT = cnt) (hF : SccFin n NE ef et (A2.a aFin) cnt)
    (hcol : ∀ x < n, A2.a aCol x = 2) :
    IRuns K sccPhase2 A2 (800 * (3 * n + NE) + 40) (fun B => sccFrm A0 B ∧ ∀ x < n,
      (∃ c < n, B.a aComp x = c ∧ Relation.ReflTransGen (sccE NE ef et) x c ∧
        Relation.ReflTransGen (sccE NE ef et) c x) ∧
      ∀ y < n, (B.a aComp x = B.a aComp y ↔ Relation.ReflTransGen (sccE NE ef et) x y ∧
        Relation.ReflTransGen (sccE NE ef et) y x)) := by
  have hR := hc.room
  unfold Room at hR
  have hcn := hF.cnt_le
  set pre : List HS := [.mov sccI sccCNT, .setc sccZ 0, .sub sccC sccZ sccI, .sub sccC sccC sccSP]
    with hpre
  have e : sccPhase2 = seqs (pre ++ [.loop sccC sccBody2]) := rfl
  have hw : wcost (seqs pre) ≤ 35 := by rw [hpre]; decide
  rw [e]
  refine (scc_wp_seqs pre _ A2 _ _ ?_).mono (c := wcost (seqs pre) + (800 * (3 * n + NE) + 5))
    (by omega) (fun B h => h)
  rw [hpre]
  simp only [seqs, wp, ISt.setv_v, ISt.setv_a, sccI, sccSP, sccCNT, sccC, sccZ]
  simp only [sccSP, sccCNT] at hsp hcnt
  simp only [hsp, hcnt]
  refine ⟨by simp, by simp; omega, by simp; omega, ?_⟩
  apply scc_seqs_one
  set A3 := (((A2.setv 8 (cnt : ℤ)).setv 18 0).setv 16 (0 - cnt)).setv 16 (0 - cnt - 0) with hA3
  have hfr3 : sccFrm A0 A3 := by
    refine scc_frm_trans hfr ?_
    refine scc_frm_trans (scc_frm_setv _ 8 (by decide) _) (scc_frm_trans (scc_frm_setv _ 18 (by decide) _)
      (scc_frm_trans (scc_frm_setv _ 16 (by decide) _) (scc_frm_setv _ 16 (by decide) _)))
  have hI : SccInv2 n NE ef et A0 (A2.a aFin) cnt A3 := by
    refine ⟨cnt, 0, A3.v sccL, by simp [hA3, sccI], by simp [hA3, sccSP, hsp], rfl,
      by simp [hA3, sccC], hfr3, fun l => by simp [hA3], ?_⟩
    exact scc_I2_init _ _ _ _ _ (fun x hx => by simpa [hA3] using hcol x hx)
  have hmu : sccMu2 n A0 A3 ≤ 800 * (3 * n + NE) := by
    unfold sccMu2 sccPhi2
    have : ∀ x ∈ Finset.range n, sccW2 (A0.a aRS) (A3.a aCol) (A3.a aPtr) x = 2 + sccDeg (A0.a aRS) x := by
      intro x hx; rw [Finset.mem_range] at hx
      simp [sccW2, hA3, hcol x hx]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, scc_deg_sum hc.inn]
    simp [hA3, sccI]; omega
  refine ((scc_loop2 hc hF A3 hI).mono (by omega) (fun B hB => ?_))
  obtain ⟨⟨k, sp, L, hk, hspB, hL, hC, hfrB, hfinB, hIB⟩, hneg⟩ := hB
  have hk0 : k = 0 := by rw [hC] at hneg; omega
  have hsp0 : sp = 0 := by rw [hC] at hneg; omega
  subst hk0; subst hsp0
  have hall := scc_I2_final hF hIB
  refine ⟨hfrB, fun x hx => ⟨hIB.comp_ok x hx (hall x hx), fun y hy => ⟨fun e => ?_, fun ⟨r1, r2⟩ =>
    hIB.comp_eq x hx y hy (hall x hx) (hall y hy) r1 r2⟩⟩⟩
  obtain ⟨c, hc', ec, rxc, rcx⟩ := hIB.comp_ok x hx (hall x hx)
  obtain ⟨d, hd, ed, ryd, rdy⟩ := hIB.comp_ok y hy (hall y hy)
  rw [ec, ed] at e
  have hcd : c = d := by exact_mod_cast e
  subst hcd
  exact ⟨rxc.trans rdy, ryd.trans rcx⟩

end Init

end ChenCapacityTerminals.Exact.HV

end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

theorem scc_node_rtg {NE : ℕ} {ef et : ℕ → ℕ} {isNode : ℕ → Prop}
    (hnode : ∀ i < NE, isNode (et i)) {x c : ℕ} (h : Relation.ReflTransGen (sccE NE ef et) x c)
    (hx : isNode x) : isNode c := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ => obtain ⟨i, hi, _, rfl⟩ := hbc; exact hnode i hi

def sccProg : HS := sccProg0

theorem scc_ok : SCCSpec sccProg := by
  intro K n NE A isNode ef et hn hne hone hroom hpart hedge hqs hqa hrs hra
  have hc : SccCtx K n NE ef et A :=
    { vn := hn, vone := hone, room := hroom, ef_eq := fun i hi => (hedge i hi).1,
      et_eq := fun i hi => (hedge i hi).2.1, ef_lt := fun i hi => (hedge i hi).2.2.1,
      et_lt := fun i hi => (hedge i hi).2.2.2.1,
      out := ⟨fun i hi => (hedge i hi).2.2.1, hqs, hqa⟩,
      inn := ⟨fun i hi => (hedge i hi).2.2.2.1, hrs, hra⟩ }
  have hrun := IRuns.seqs_cons (K := K) (s := sccInit) (r := [sccPhase1, sccPhase2])
    (scc_init_runs hc) (fun A1 h1 => IRuns.seqs_cons (scc_phase1_runs hc A1 h1.1 h1.2)
      (fun A2 h2 => by
        obtain ⟨cnt, hfr2, hsp2, hF, hcnt, hcol2⟩ := h2
        exact IRuns.seqs_cons (scc_phase2_runs hc A2 cnt hfr2 hsp2 hcnt hF hcol2)
          (fun B hB => (IRuns.seqs_nil B).mono le_rfl (fun B' e => e ▸ hB))))
  refine hrun.mono (by nlinarith) (fun B hB => ?_)
  obtain ⟨hfr, hcomp⟩ := hB
  refine ⟨⟨fun x hx => hfr.2.1 x ?_, fun t ht => funext fun l => hfr.2.2 t l ?_ ?_ ?_ ?_ ?_, hfr.1⟩, ?_⟩
  · simp [scratchV] at hx; omega
  · intro e; exact ht (by simp [e])
  · intro e; exact ht (by simp [e])
  · intro e; exact ht (by simp [e])
  · intro e; exact ht (by simp [e])
  · intro e; exact ht (by simp [e])
  · intro E x hx hnx
    obtain ⟨⟨c, hcn, ec, r1, r2⟩, hiff⟩ := hcomp x hx
    exact ⟨⟨c, ec, hcn, scc_node_rtg (fun i hi => (hedge i hi).2.2.2.2.2) r1 hnx, r1, r2⟩,
      fun y hy _ => hiff y hy⟩

end ChenCapacityTerminals.Exact.HV

end


