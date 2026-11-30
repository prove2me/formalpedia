-- Prove2me | Definitions.hex_6c.hex_5a.Def_ForgetAltPkA_L02_001
-- name    : ForgetAltPkA_L02_001
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:55:39.678307+00:00
-- url     : https://prove2.me/theorems/6c5ace7b-cd1f-5eaa-a90f-365145557909
-- title:
--   Forgetting Alternation packaged proof, part 02_001
-- statement:
--   Packaged Lean module bundle of the verified reduction from shortest augmenting paths to double paths (Izumi–Kitamura–Yamaguchi, *Forgetting Alternation and Blossoms*, Theorem 1.1): Light-language programs, their specifications and correctness proofs, the word-RAM emulator, and the glue to the word RAM `EndStatement`. This bundle is part `ForgetAltPkA_L02_001` of a dependency-ordered chain; it contains only definitions and proved lemmas (no `sorry`).
-- source:
--   Izumi–Kitamura–Yamaguchi, Forgetting Alternation and Blossoms, STOC 2027 submission #1676, Theorem 1.1 (pp. 3–4) and Section 3

import Theorems.hex_e6.hex_ea.Thm_Light_Compiler_Fits_inRange
import Definitions.hex_3d.hex_43.Def_ForgetAltPkA_L01_000
set_option autoImplicit false
section
set_option autoImplicit false
namespace ForgetAlt.FA.Glue
open ThreeSumApsp.WordRam Light Light.Compiler ForgetAlt BergeMatching.Core
open EndStatement (Instr exec loadWords)
theorem loadWords_nat {W : ℕ} (ws : List ℤ) (a : ℕ) :
    loadWords W ws (a : ℤ) = wd W (memOf ws a) := by
  simp [loadWords, memOf, wd]
theorem loadWords_neg {W : ℕ} (ws : List ℤ) {a : ℤ} (ha : a < 0) : loadWords W ws a = wd W 0 := by
  simp [loadWords, ha, wd]
theorem initMem_bnd {n : ℕ} (x : AugInstance n) (a : ℕ) :
    0 ≤ initMem x a ∧ initMem x a ≤ n + x.edges.length := by
  unfold initMem memOf
  rw [List.getD_eq_getElem?_getD]
  cases h : ((n : ℤ) :: augInput x)[a]? with
  | none => simp only [Option.getD_none]; omega
  | some w =>
    have hw := List.mem_of_getElem? h
    simp only [Option.getD_some]
    simp only [augInput, List.mem_cons, List.mem_flatMap] at hw
    rcases hw with rfl | rfl | ⟨e, he, hw⟩
    · omega
    · omega
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hw
      have h1 := e.1.isLt; have h2 := e.2.1.isLt
      rcases hw with rfl | rfl | rfl
      · omega
      · omega
      · split <;> omega
theorem word_ge (n m : ℕ) : ((n + m : ℕ) : ℤ) ≤ (limOf n m).word := by
  show _ ≤ 4096 * bOf n m ^ 4
  have h1 : (1 : ℤ) ≤ bOf n m := by unfold bOf; omega
  have h2 : ((n + m : ℕ) : ℤ) ≤ bOf n m := by unfold bOf; push_cast; omega
  have h3 : bOf n m ≤ bOf n m ^ 4 := by
    calc bOf n m = bOf n m ^ 1 := (pow_one _).symm
      _ ≤ bOf n m ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
  linarith
theorem no_sap_of_nil {n : ℕ} (x : AugInstance n) (hm : x.edges = []) :
    IsMaximalSAPFamily x.matching [] := by
  refine ⟨⟨by simp, List.Pairwise.nil⟩, fun u v p hp => ?_⟩
  exfalso
  obtain ⟨⟨-, hne, -, -⟩, -⟩ := hp
  cases p with
  | nil => exact hne rfl
  | cons h _ =>
    simp [AugInstance.graph, hm] at h
theorem nine_le (s : ℕ) (hs : 1 ≤ s) : 9 ≤ 2 ^ kof s := by
  have h1 : 2 ^ 42 ≤ 2 ^ 42 * s ^ 3 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 3)
  exact le_trans (le_trans (by norm_num) h1) (K_gt s).le
theorem case_skip {P : Program} (hP0 : P[0]? = some mainBody) (hP1 : P[1]? = some phase1Body)
    (hTs : T_skip) (hF : frameSize P ≤ 2 ^ 20) (hD : dispPos P false ≤ 2 ^ 20)
    (emu : List Instr → ℕ → List Instr) (A : List Instr) (mx : Bool) {n : ℕ} (x : AugInstance n)
    (hx : x.Valid) (hm : x.edges.length = 0) {W : ℕ}
    (hW : 200 * (Nat.log2 (augSize x) + 1) ≤ W) :
    ∃ t ≤ ramSteps P false 100 + 6, (AugProblem mx).SolvedBy (n := n) ⟨x, hx⟩ (Bcode P emu A) W t := by
  have hfit : Fits W (limOf n 0) (dispPos P false) (stackCells P (limOf n 0)) :=
    fits_of (n := n) (m := 0) hF hD (by simpa [augSize, hm] using hW)
  have hW3 : 3 ≤ W := by omega
  have hword := word_ge n 0
  have hK := K_gt (n + 0 + 2)
  obtain ⟨σ', c, hex, hc, h2, h8⟩ := hTs (limOf n 0) P x hm (by simp [limOf])
    (nine_le (n + 0 + 2) (by omega))
    (by have : (200 : ℤ) ≤ ((n + 0 + 2 : ℕ) : ℤ) * 1024 := by push_cast; omega
        show (200 : ℤ) ≤ 4096 * bOf n 0 ^ 4
        have h1 : (1 : ℤ) ≤ bOf n 0 := by unfold bOf; omega
        have h3 : bOf n 0 ≤ bOf n 0 ^ 4 := by
          calc bOf n 0 = bOf n 0 ^ 1 := (pow_one _).symm
            _ ≤ bOf n 0 ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
        unfold bOf at h3 ⊢; push_cast at h3 ⊢; nlinarith)
    (by push_cast at hword; linarith) hP0 hP1
  set m0 := loadWords W ((n : ℤ) :: augInput x)
  have hbd : ∀ a, |initMem x a| ≤ (limOf n 0).word := fun a => by
    have := initMem_bnd x a; rw [abs_le]; rw [hm] at this; push_cast at this; push_cast at hword; constructor <;> linarith
  obtain ⟨n1, m', hn1, run, hmem, -, -, ha1, -, -, hneg, hzero⟩ :=
    Comp.run_to_tail hex hfit (fun a _ => loadWords_nat _ a) hbd
      (loadWords_neg _ (by simp [cARG1])) (loadWords_neg _ (by simp [cARG2]))
      (by simpa using (show (0:ℤ) ≤ (limOf n 0).word by push_cast at hword; linarith))
      (by simpa using (show (0:ℤ) ≤ (limOf n 0).word by push_cast at hword; linarith))
  have h9 : 9 ≤ (limOf n 0).space := nine_le (n + 0 + 2) (by omega)
  have hm8 : m' 8 = wd W 1 := by simpa [h8] using hmem 8 (by omega)
  have hm2 : m' 2 = wd W 0 := by simpa [h2] using hmem 2 (by omega)
  obtain ⟨m'', hex2, hagree⟩ := router_skip (P := P) (emu := emu) (A := A) hW3
    (by rw [ha1]; exact loadWords_neg _ (by simp [cARG1])) hm8 hzero
  have run' := (steps_B emu A run).trans (steps_jump emu A hW3 hneg)
  have hexec := exec_of_steps_exec run' hex2
  refine ⟨n1 + 1 + 5, ?_, true, m'', hexec, by simp [AugProblem], [], ?_, ?_, ?_⟩
  · have : ramSteps P false c ≤ ramSteps P false 100 := by
      unfold ramSteps; have := Nat.mul_le_mul_left (stepsPerStep (dispPos P false)) hc; omega
    omega
  · intro i hi
    simp only [encPaths, List.length_nil, List.flatMap_nil, List.length_cons] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hl : (augInput x).length = 1 := by
      simp [augInput, List.eq_nil_of_length_eq_zero hm]
    have hl' : ((AugProblem mx).input ⟨x, hx⟩).length = 1 := hl
    rw [hl']
    show (m'' ((1 + 1 + 0 : ℕ) : ℤ)).toInt = _
    rw [show ((1 + 1 + 0 : ℕ) : ℤ) = 2 by norm_num, hagree 2 (by simp [cD]), hm2,
      toInt_wd (inRange_small hW3 (by norm_num))]
    simp [encPaths]
  · exact (no_sap_of_nil x (List.eq_nil_of_length_eq_zero hm)).1
  · intro _; exact no_sap_of_nil x (List.eq_nil_of_length_eq_zero hm)
end ForgetAlt.FA.Glue
end
section
set_option autoImplicit false
set_option linter.unnecessarySeqFocus false
namespace ForgetAlt.FA.LT
open Light ECL ForgetAlt BergeMatching.Core ForgetAlt.FA
theorem run_main1 {lim : Limits} {P : Program} {μ : ℕ → ℤ} {T : ℕ} {R : (ℕ → ℤ) → Prop}
    (hw : (1 : ℤ) ≤ lim.word) (hd : 2 ≤ lim.depth)
    (hP0 : P[0]? = some mainBody) (hP1 : P[1]? = some phase1Body)
    (h : Ends lim P 2 phase1Body ⟨frame [0], μ⟩ T (fun σ => R σ.mem)) :
    Ends lim P 0 (mainStmt 0) ⟨frame [0, 0, 0], μ⟩ (T + 20) (fun σ => R σ.mem) := by
  refine Ends.call' (T + 11) (by simp) hP0 (by omega) ?_ (by simp <;> omega)
  refine Ends.ite' (T + 6) ⟨trivial, ?_⟩ (fun _ => ?_) (fun hc => absurd ?_ hc) ?_
  · simpa [C] using hw
  · refine Ends.call' T ?_ hP1 (by omega) ?_ ?_
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      show ((0 : ℕ) : ℤ) ≤ lim.word
      push_cast; omega
    · simpa [C, Expr.val] using h
    · simp [C, Expr.cost] <;> omega
  · simp [V, C, Expr.val, frame]
  · simp [V, C, Expr.cost, Cond.cost] <;> omega
theorem run_main2 {lim : Limits} {P : Program} {μ : ℕ → ℤ} {T : ℕ} {R : (ℕ → ℤ) → Prop}
    (hw : (1 : ℤ) ≤ lim.word) (hd : 2 ≤ lim.depth)
    (hP0 : P[0]? = some mainBody) (hP2 : P[2]? = some phase2Body)
    (h : Ends lim P 2 phase2Body ⟨frame [0], μ⟩ T (fun σ => R σ.mem)) :
    Ends lim P 0 (mainStmt 0) ⟨frame [0, 1, 0], μ⟩ (T + 20) (fun σ => R σ.mem) := by
  refine Ends.call' (T + 11) (by simp) hP0 (by omega) ?_ (by simp <;> omega)
  refine Ends.ite' (T + 6) ⟨trivial, ?_⟩ (fun hc => absurd hc ?_) (fun _ => ?_) ?_
  · simpa [C] using hw
  · simp [V, C, Expr.val, frame]
  · refine Ends.call' T ?_ hP2 (by omega) ?_ ?_
    · intro e he
      simp only [List.mem_singleton] at he
      subst he
      show ((0 : ℕ) : ℤ) ≤ lim.word
      push_cast; omega
    · simpa [C, Expr.val] using h
    · simp [C, Expr.cost] <;> omega
  · simp [V, C, Expr.cost, Cond.cost] <;> omega
theorem SpecP0.call {c : Ctx} {P : Program} {h : ℕ} {body : Stmt} {args : List ℤ}
    {Pre : (ℕ → ℤ) → Prop} {T : (ℕ → ℤ) → ℕ} {Post : (ℕ → ℤ) → (ℕ → ℤ) → ℤ → Prop}
    (hs : SpecP0 c P h body args Pre T Post) {d : ℕ} {σ : State} {p : ℕ} {argsE : List Expr} {x : ℕ}
    {Q : State → Prop} {TT : ℕ}
    (hp : P[p]? = some body) (hd : d + 1 + h ≤ c.lim.depth) (hd' : d < c.lim.depth)
    (hsafe : ∀ e ∈ argsE, e.Safe c.lim σ) (hvals : argsE.map (·.val σ) = args)
    (hargs : ∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B) (hmb : MB c.B σ.mem) (hpre : Pre σ.mem)
    (hQ : ∀ μ' r, MB c.B μ' → 0 ≤ r → r ≤ c.B → Post σ.mem μ' r →
      Q ⟨Function.update σ.loc x r, μ'⟩)
    (hT : (argsE.map Expr.cost).sum + 3 + T σ.mem ≤ TT) :
    Ends c.lim P d (.call p (C 0 :: argsE) x) σ TT Q := by
  have := hs hargs (d + 1) σ.mem hd hmb hpre
  have hv : (C 0 :: argsE).map (·.val σ) = 0 :: args := by simp [hvals, C, Expr.val]
  rw [← hv] at this
  have hsafe' : ∀ e ∈ C 0 :: argsE, e.Safe c.lim σ := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · show ((0 : ℕ) : ℤ) ≤ c.lim.word
      have := c.B4; have := c.B_ge; push_cast; omega
    · exact hsafe e he
  refine Ends.call' (T σ.mem) hsafe' hp hd' (Ends.mono' this le_rfl ?_) ?_
  · rintro σ' ⟨h1, h2, h3, h4⟩
    exact hQ _ _ h1 h2 h3 h4
  · simp only [List.map_cons, List.sum_cons, C, Expr.cost]; omega
section init
variable {n : ℕ} (x : AugInstance n)
theorem initMem_one : initMem x 1 = (x.edges.length : ℤ) := by
  simp [initMem, memOf, augInput]
theorem initMem_bnd : ∀ a, 0 ≤ initMem x a ∧ initMem x a ≤ (n : ℤ) + x.edges.length := by
  have hall : ∀ w ∈ ((n : ℤ) :: augInput x), 0 ≤ w ∧ w ≤ (n : ℤ) + x.edges.length := by
    intro w hw
    simp only [augInput, List.mem_cons, List.mem_flatMap] at hw
    rcases hw with rfl | rfl | ⟨e, -, he⟩
    · constructor <;> omega
    · constructor <;> omega
    · simp only [List.not_mem_nil, or_false] at he
      have h1 := e.1.isLt
      have h2 := e.2.1.isLt
      rcases he with rfl | rfl | rfl
      · constructor <;> omega
      · constructor <;> omega
      · split_ifs <;> constructor <;> omega
  intro a
  simp only [initMem, memOf]
  rw [List.getD_eq_getElem?_getD]
  cases hg : ((n : ℤ) :: augInput x)[a]? with
  | none => simp; omega
  | some w =>
    simp only [Option.getD_some]
    exact hall w (List.mem_of_getElem? hg)
end init
theorem nodup_foldl_addV {n : ℕ} (l acc : List (Fin n)) (h : acc.Nodup) :
    (l.foldl addV acc).Nodup := by
  induction l generalizing acc with
  | nil => simpa
  | cons a l ih =>
    apply ih
    unfold addV; split_ifs with ha
    · exact h
    · exact h.append (List.nodup_singleton a) (by simpa using ha)
theorem n0_le_n {n : ℕ} (x : AugInstance n) : n0 x ≤ n := by
  have := (nodup_foldl_addV (endpts x) [] List.nodup_nil).length_le_card
  simpa [n0, vertsOf] using this
theorem length_foldl_addV {n : ℕ} (l acc : List (Fin n)) :
    (l.foldl addV acc).length ≤ acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (addV acc a)
    have h2 : (addV acc a).length ≤ acc.length + 1 := by
      unfold addV; split_ifs <;> simp
    omega
theorem n0_le_2m {n : ℕ} (x : AugInstance n) : n0 x ≤ 2 * x.edges.length := by
  have h := length_foldl_addV (endpts x) []
  have h2 : (endpts x).length = 2 * x.edges.length := by
    unfold endpts
    induction x.edges with
    | nil => simp
    | cons e l ih => simp [List.flatMap_cons] at ih ⊢; omega
  unfold n0 vertsOf; simp at h; omega
def Agr (c : Ctx) (hs rs : List ℕ) (μ μ' : ℕ → ℤ) : Prop :=
  (∀ a ∈ hs, μ' a = μ a) ∧ ∀ r ∈ rs, ∀ i, ar c.m μ' r i = ar c.m μ r i
theorem Agr.mono {c : Ctx} {hs rs hs' rs' : List ℕ} {μ μ' : ℕ → ℤ} (h : Agr c hs rs μ μ')
    (hh : hs' ⊆ hs) (hr : rs' ⊆ rs) : Agr c hs' rs' μ μ' :=
  ⟨fun a ha => h.1 a (hh ha), fun r hr' i => h.2 r (hr hr') i⟩
def hs2 : List ℕ := [2, 3, 4, 5, 6, 7]
def rs2 : List ℕ := [4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18]
def hs5 : List ℕ := [2, 3, 4, 5, 6, 7, 14]
def rs5 : List ℕ := [4, 5, 6, 7, 8, 9, 10, 11, 12, 16, 17, 18, 33, 36, 37, 38, 39, 40]
section congr
variable {c : Ctx} {n : ℕ} {x : AugInstance n} {μ μ' : ℕ → ℤ}
theorem St1_congr (h : Agr c hs2 rs2 μ μ') (h1 : St1 c x μ) : St1 c x μ' := by
  have e2 := h.1 2 (by simp [hs2])
  have e3 := h.1 3 (by simp [hs2])
  have e4 := h.1 4 (by simp [hs2])
  have e5 := h.1 5 (by simp [hs2])
  have e6 := h.1 6 (by simp [hs2])
  have e7 := h.1 7 (by simp [hs2])
  have aINV := h.2 rINV (by simp [rs2, rINV])
  have aMATE := h.2 rMATE (by simp [rs2, rMATE])
  have aXU := h.2 rXU (by simp [rs2, rXU])
  have aXV := h.2 rXV (by simp [rs2, rXV])
  have aXM := h.2 rXM (by simp [rs2, rXM])
  have aXP := h.2 rXP (by simp [rs2, rXP])
  have aDEG := h.2 rDEG (by simp [rs2, rDEG])
  have aSTART := h.2 rSTART (by simp [rs2, rSTART])
  have aADJ := h.2 rADJ (by simp [rs2, rADJ])
  simp only [St1] at h1 ⊢
  simp only [e2, e3, e4, e5, e6, e7, aINV, aMATE, aXU, aXV, aXM, aXP, aDEG, aSTART, aADJ]
  exact h1
theorem St2_congr (h : Agr c hs2 rs2 μ μ') (h2 : St2 c x μ) : St2 c x μ' := by
  have aDE := h.2 rDE (by simp [rs2, rDE])
  have aDO := h.2 rDO (by simp [rs2, rDO])
  have aPAR := h.2 rPAR (by simp [rs2, rPAR])
  have fPAR : ar c.m μ' rPAR = ar c.m μ rPAR := funext aPAR
  obtain ⟨h1, h2a, h2b, h2c⟩ := h2
  refine ⟨St1_congr h h1, ?_, ?_, ?_⟩
  · simpa only [aDE, aDO] using h2a
  · simpa only [aPAR] using h2b
  · rw [fPAR]; exact h2c
theorem St4_congr {D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x))}
    (h : Agr c hs5 rs5 μ μ') (h4 : St4 c x D μ) : St4 c x D μ' := by
  have aDEC := h.2 rDEC (by simp [rs5, rDEC])
  obtain ⟨h2, hD, hdec⟩ := h4
  exact ⟨St2_congr (h.mono (by decide) (by decide)) h2, hD, fun a ha => by rw [aDEC]; exact hdec a ha⟩
theorem St5_congr {D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x))}
    (h : Agr c hs5 rs5 μ μ') (h5 : St5 c x D μ) : St5 c x D μ' := by
  have e14 := h.1 14 (by simp [hs5])
  have aPAR := h.2 rPAR (by simp [rs5, rPAR])
  have fPAR : ar c.m μ' rPAR = ar c.m μ rPAR := funext aPAR
  have aPAR2 := h.2 rPAR2 (by simp [rs5, rPAR2])
  have fPAR2 : ar c.m μ' rPAR2 = ar c.m μ rPAR2 := funext aPAR2
  have aDS := h.2 rDS (by simp [rs5, rDS])
  have aDT := h.2 rDT (by simp [rs5, rDT])
  have aDY := h.2 rDY (by simp [rs5, rDY])
  have aDZ := h.2 rDZ (by simp [rs5, rDZ])
  obtain ⟨h4, h14, hpar, hpb, hk⟩ := h5
  refine ⟨St4_congr h h4, by rw [e14]; exact h14, ?_, ?_, ?_⟩
  · rw [fPAR2, fPAR]; exact hpar
  · simpa only [aPAR2] using hpb
  · simpa only [aDS, aDT, aDY, aDZ] using hk
theorem Agr.of_same {hs rs : List ℕ} (hS : Same c hs rs (fun _ => False) μ μ')
    (hhs : ∀ a ∈ hs, a < 64) (hrs : ∀ r ∈ rs, r < 64)
    (hdisj1 : ∀ a ∈ hs5, a ∉ hs) (hdisj2 : ∀ r ∈ rs5, r ∉ rs) : Agr c hs5 rs5 μ μ' := by
  refine ⟨fun a ha => hS a (hdisj1 a ha) ?_ (fun h => h), fun r hr i => ?_⟩
  · intro r _ i hc
    have := @cell_ge c.m r i
    have : a < 64 := (by decide : ∀ a ∈ hs5, a < 64) a ha
    omega
  · have hr64 : r < 64 := (by decide : ∀ r ∈ rs5, r < 64) r hr
    refine hS _ ?_ ?_ (fun h => h)
    · intro hm
      have := hhs _ hm
      have := @cell_ge c.m r i
      omega
    · intro r' hr' i' hc
      have := cell_inj hr64 (hrs r' hr') hc
      exact hdisj2 r hr (this.1 ▸ hr')
theorem Agr.symm {hs rs : List ℕ} (h : Agr c hs rs μ μ') : Agr c hs rs μ' μ :=
  ⟨fun a ha => (h.1 a ha).symm, fun r hr i => (h.2 r hr i).symm⟩
end congr
end ForgetAlt.FA.LT
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.Glue
open ThreeSumApsp.WordRam Light Light.Compiler ForgetAlt BergeMatching.Core
theorem sum_map_const' {α : Type} (l : List α) (k : ℕ) : (l.map (fun _ => k)).sum = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
theorem augInput_length {n : ℕ} (x : AugInstance n) : (augInput x).length = 1 + 3 * x.edges.length := by
  unfold augInput
  simp only [List.length_cons, List.length_flatMap, List.length_nil]
  rw [sum_map_const']; ring
theorem dpInput_length {N : ℕ} (I : DPInstance N) :
    (dpInput I).length = 2 + N + 2 * (I.arcs.length + I.bridges.length) := by
  unfold dpInput
  simp only [List.length_append, List.length_cons, List.length_flatMap, List.length_ofFn,
    List.length_nil]
  rw [sum_map_const', sum_map_const']; ring
theorem dpWords_length_le (hs : M_sizes) {n : ℕ} (x : AugInstance n) (hx : x.Valid) :
    (dpWords x).length ≤ 4 * x.edges.length + 3 := by
  have h1 := (hs x hx).1
  have h2 := LT.n0_le_2m x
  simp only [dpWords, List.length_cons, dpInput_length]
  omega
theorem Tenv_le (T : ℕ → ℕ → ℕ) {a b n m : ℕ} (ha : a ≤ n) (hb : b ≤ m) : T a b ≤ Tenv T n m := by
  unfold Tenv
  have hm : (a, b) ∈ (Finset.range (n + 1)) ×ˢ (Finset.range (m + 1)) :=
    Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩
  exact Finset.le_sup (f := fun p : ℕ × ℕ => T p.1 p.2) hm
theorem log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rw [log2_eq, log2_eq]; exact Nat.log_mono_right h
theorem J_le {J n : ℕ} (hn : 1 ≤ n) (h : 2 ^ J ≤ 2 * n + 2) : J ≤ Nat.log 2 n + 2 := by
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : 2 ^ J < 2 ^ (Nat.log 2 n + 3) := by
    rw [show Nat.log 2 n + 3 = (Nat.log 2 n + 1) + 2 by ring, pow_add]; omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
  omega
end ForgetAlt.FA.Glue
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.Glue
open ThreeSumApsp.WordRam Light Light.Compiler ForgetAlt BergeMatching.Core
open EndStatement (Instr exec loadWords)
noncomputable def ctxOf (n m : ℕ) : Ctx where
  n := n
  m := m
  lim := limOf n m
  B := bOf n m
  hl := limOK n m
  hB := by unfold bOf; push_cast; omega
  hdepth := by simp [limOf]
def Xmain (P : Program) (K1 K2 Ce CA c0 : ℕ) (T : ℕ → ℕ → ℕ) (n m : ℕ) : ℕ :=
  2 * (dispPos P false + frameSize P + 13) +
    2 * dispPos P false * ((K1 + K2) * (m + 1) * (Nat.log 2 n + 1)) + 10 +
    Ce * (CA * (Tenv T n m + 1)) +
    c0 * ((4 * m + 3) + (6 * m + 1) * (Nat.log 2 n + 3) + Nat.log2 (n + m + 2) + 1)
theorem phase1_to_emu {P : Program} (emu : List Instr → ℕ → List Instr) (A : List Instr)
    {n : ℕ} (x : AugInstance n) {W : ℕ} (hW3 : 3 ≤ W)
    (hfit : Fits W (limOf n x.edges.length) (dispPos P false) (stackCells P (limOf n x.edges.length)))
    (hlow : 2 * lowCell P false (limOf n x.edges.length) < 2 ^ kof (n + x.edges.length + 2))
    {σ3 : State} {c1 : ℕ}
    (hex : Exec (limOf n x.edges.length) P 0 (mainStmt 0) ⟨frame [0, 0, 0], initMem x⟩ σ3 c1)
    (h8 : σ3.mem 8 = 0) :
    ∃ n1 m1, n1 ≤ ramSteps P false c1 + 6 ∧
      Steps (Bcode P emu A) n1 ⟨0, loadWords W ((n : ℤ) :: augInput x)⟩ ⟨Rpos P + 6, m1⟩ ∧
      (∀ a : ℕ, a < 2 ^ kof (n + x.edges.length + 2) → m1 a = wd W (σ3.mem a)) ∧
      (∀ a : ℤ, (2 ^ kof (n + x.edges.length + 2) : ℤ) ≤ a ∨
        2 * a ≤ -(2 ^ kof (n + x.edges.length + 2) : ℤ) → m1 a = 0) ∧
      m1 (-1) = 0 ∧ m1 (-2) = 0 := by
  set m := x.edges.length with hmdef
  set K := 2 ^ kof (n + m + 2) with hK
  have hword := word_ge n m
  have hbd : ∀ a, |initMem x a| ≤ (limOf n m).word := fun a => by
    have := initMem_bnd x a; rw [abs_le]; push_cast at hword; constructor <;> linarith
  have hw0 : (0 : ℤ) ≤ (limOf n m).word := by push_cast at hword; linarith
  obtain ⟨n1, m', hn1, run, hmem, -, -, ha1, ha2, far, hneg, hzero⟩ :=
    Comp.run_to_tail hex hfit (fun a _ => loadWords_nat _ a) hbd
      (loadWords_neg _ (by simp [cARG1])) (loadWords_neg _ (by simp [cARG2]))
      (by simpa using hw0) (by simpa using hw0)
  have h9 : 9 ≤ (limOf n m).space := nine_le (n + m + 2) (by omega)
  have hm8 : m' 8 = wd W 0 := by simpa [h8] using hmem 8 (by omega)
  obtain ⟨m1, srun, hag⟩ := router_run (P := P) (emu := emu) (A := A) hW3
    (by rw [ha1]; exact loadWords_neg _ (by simp [cARG1])) hm8 hzero hneg
  have runA := ((steps_B emu A run).trans (steps_jump emu A hW3 hneg)).trans srun
  have hlow25 : 25 ≤ lowCell P false (limOf n m) := by unfold lowCell; omega
  have hlowZ : (2 * lowCell P false (limOf n m) : ℤ) < K := by exact_mod_cast hlow
  have hinlen : ((n : ℤ) :: augInput x).length < K := by
    simp only [List.length_cons, augInput_length]
    have h2 := K_gt (n + m + 2)
    have h3 : n + m + 2 ≤ (n + m + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have : 1 + 3 * m + 1 ≤ 2 ^ 42 * (n + m + 2) ^ 3 := by
      have : (n + m + 2) ^ 3 ≤ 2 ^ 42 * (n + m + 2) ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
      omega
    omega
  refine ⟨n1 + 1 + 5, m1, by omega, runA, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [hag a (by unfold cD; omega)]
    exact hmem a ha
  · intro a ha
    have hKc : ((K : ℕ) : ℤ) = (2 : ℤ) ^ kof (n + m + 2) := by rw [hK]; push_cast; rfl
    rw [← hKc] at ha
    rcases ha with ha | ha
    · rw [hag a (by unfold cD; omega), far a (Or.inr (by show ((2 ^ kof (n + m + 2) : ℕ) : ℤ) ≤ a; omega))]
      have hinl : ((n : ℤ) :: augInput x).length ≤ a.toNat := by omega
      simp only [loadWords, show ¬ a < 0 by omega, if_false]
      rw [List.getD_eq_default _ _ hinl]
      simp
    · rw [hag a (by unfold cD; omega), far a (Or.inl (by omega))]
      simp [loadWords, show a < 0 by omega]
  · rw [hag _ (by simp [cD]), show (-1 : ℤ) = cARG1 by rfl, ha1]
    simp [loadWords, cARG1]
  · rw [hag _ (by simp [cD]), show (-2 : ℤ) = cARG2 by rfl, ha2]
    simp [loadWords, cARG2]
end ForgetAlt.FA.Glue
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.Glue
open ThreeSumApsp.WordRam Light Light.Compiler ForgetAlt BergeMatching.Core ECL
open EndStatement (Instr exec loadWords)
open EndStatement ThreeSumApsp.WordRam in
def EmuSpec (emu : List Instr → ℕ → List Instr) (A : List Instr) (Ce c0 : ℕ) : Prop :=
  ∀ (E0 : ℕ) (code : List Instr), CodeAt code E0 (emu A E0) →
    ∀ (W nn mm : ℕ) (μ3 : ℕ → ℤ) (m1 : ℤ → BitVec W),
      c0 * (Nat.log2 (nn + mm + 2) + 1) ≤ W →
      (∀ a, 0 ≤ μ3 a ∧ μ3 a ≤ 2 ^ 20 * ((nn + mm + 2 : ℕ) : ℤ)) →
      μ3 2 = nn → μ3 3 = mm → μ3 4 = BASE mm → (μ3 8 = 0 ∨ μ3 8 = 1) →
      μ3 9 ≤ 8 * ((nn + mm + 2 : ℕ) : ℤ) → μ3 10 ≤ 8 * ((nn + mm + 2 : ℕ) : ℤ) →
      2 ^ (μ3 11).toNat ≤ 8 * (nn + mm + 2) →
      (∀ a : ℕ, a < 2 ^ kof (nn + mm + 2) → m1 a = wd W (μ3 a)) →
      (∀ a : ℤ, (2 ^ kof (nn + mm + 2) : ℤ) ≤ a ∨ 2 * a ≤ -(2 ^ kof (nn + mm + 2) : ℤ) → m1 a = 0) →
      m1 (-1) = 0 →
      (μ3 8 = 1 → ∃ t ≤ c0, ∃ m2, exec code t E0 m1 = some (true, m2) ∧
        ∀ a : ℕ, a < 2 ^ kof (nn + mm + 2) → m2 a = m1 a) ∧
      (μ3 8 = 0 → ∀ (tA : ℕ) (vA : Bool) (mA : ℤ → BitVec (W - kof (nn + mm + 2))),
        exec A tA 0 (loadWords (W - kof (nn + mm + 2)) (stagedWords mm μ3)) = some (vA, mA) →
        ∃ t ≤ Ce * tA + c0 * ((μ3 9).toNat + (μ3 10).toNat * ((μ3 11).toNat + 1) +
            Nat.log2 (nn + mm + 2) + 1),
          ∃ m2, Steps code t ⟨E0, m1⟩ ⟨0, m2⟩ ∧
            (∀ a : ℕ, a < 2 ^ kof (nn + mm + 2) →
              m2 a = wd W (mu4 mm μ3 (fun k => (mA ((μ3 9).toNat + k : ℕ)).toInt) a)) ∧
            m2 (-1) = wd W 1 ∧ m2 (-2) = m1 (-2))
def Ph1Spec (bsIN bsCD bsABD : List (ℕ × Stmt)) (K1 : ℕ) : Prop :=
    ∀ (c : Ctx) (P : Program) (x : AugInstance c.n), x.Valid → c.m = x.edges.length →
      1 ≤ c.m → P[0]? = some mainBody → P[1]? = some phase1Body →
      HasBodies P bsIN → HasBodies P bsCD → HasBodies P bsABD →
      Ends c.lim P 0 (mainStmt 0) ⟨frame [0, 0, 0], initMem x⟩
        (K1 * (c.m + 1) * (Nat.log 2 c.n + 1))
        (fun σ' => Std c σ'.mem ∧ St3 c x σ'.mem)
def Ph2Spec (bsPARSE bsMIE bsEMIT : List (ℕ × Stmt)) (K2 : ℕ) : Prop :=
    ∀ (c : Ctx) (P : Program) (x : AugInstance c.n), x.Valid → c.m = x.edges.length →
      1 ≤ c.m → P[0]? = some mainBody → P[2]? = some phase2Body →
      HasBodies P bsPARSE → HasBodies P bsMIE → HasBodies P bsEMIT →
      ∀ (D : List (List (Fin (n0 x)) × List (Fin (n0 x)) × Fin (n0 x) × Fin (n0 x))) (μ : ℕ → ℤ),
        Std c μ → St4 c x D μ →
        Ends c.lim P 0 (mainStmt 0) ⟨frame [0, 1, 0], μ⟩
          (K2 * (c.m + 1) * (Nat.log 2 c.n + 1))
          (fun σ' => ∃ A : List (List (Fin c.n)),
            IsDisjointSAPFamily x.matching A ∧
            ((dpInst x).IsMaximalFamily D → IsMaximalSAPFamily x.matching A) ∧
            (encPaths A).length ≤ 4 * (c.n + c.m) + 4 ∧
            ∀ a (ha : a < (encPaths A).length), σ'.mem (3 * c.m + 2 + a) = (encPaths A)[a])
theorem staged_eq {c : Ctx} {n : ℕ} {x : AugInstance n} {μ : ℕ → ℤ} (h : St3 c x μ) :
    stagedWords c.m μ = dpWords x := by
  obtain ⟨-, -, h9, -, -, -, hstg⟩ := h
  apply List.ext_getElem
  · simp [stagedWords, h9]
  · intro a h1 h2
    simp only [stagedWords, List.getElem_ofFn]
    exact hstg a h2
theorem case_main {P : Program} (hP0 : P[0]? = some mainBody) (hP1 : P[1]? = some phase1Body)
    (hP2 : P[2]? = some phase2Body) (hF : frameSize P ≤ 2 ^ 20) (hD : dispPos P false ≤ 2 ^ 20)
    {bsIN bsCD bsABD bsPARSE bsMIE bsEMIT : List (ℕ × Stmt)}
    (hb1 : HasBodies P bsIN) (hb2 : HasBodies P bsCD) (hb3 : HasBodies P bsABD)
    (hb4 : HasBodies P bsPARSE) (hb5 : HasBodies P bsMIE) (hb6 : HasBodies P bsEMIT)
    {K1 K2 : ℕ} (hK1 : Ph1Spec bsIN bsCD bsABD K1) (hK2 : Ph2Spec bsPARSE bsMIE bsEMIT K2)
    (hTm : T_mu4) (hdpValid : M_dpValid) (hsizes : M_sizes)
    (emu : List Instr → ℕ → List Instr) (A : List Instr) {Ce c0 : ℕ} (hE : EmuSpec emu A Ce c0)
    (T : ℕ → ℕ → ℕ) (bA CA : ℕ) (mx : Bool)
    (hA : DPRunsWithin mx A bA (fun N I => CA * (T N (I.arcs.length + I.bridges.length) + 1)))
    {n : ℕ} (x : AugInstance n) (hx : x.Valid) (hm1 : 1 ≤ x.edges.length) {W : ℕ}
    (hW : (bA + c0 + 200) * (Nat.log2 (augSize x) + 1) ≤ W) :
    ∃ t ≤ Xmain P K1 K2 Ce CA c0 T n x.edges.length,
      (AugProblem mx).SolvedBy (n := n) ⟨x, hx⟩ (Bcode P emu A) W t := by
  set m := x.edges.length with hmdef
  have hs : augSize x = n + m + 2 := rfl
  rw [hs] at hW
  set L := Nat.log2 (n + m + 2) + 1 with hLdef
  have hL1 : 1 ≤ L := by omega
  have hW200 : 200 * L ≤ W := le_trans (Nat.mul_le_mul_right _ (by omega)) hW
  have hW3 : 3 ≤ W := by omega
  have hfit : Fits W (limOf n m) (dispPos P false) (stackCells P (limOf n m)) := fits_of hF hD hW200
  have hlow := lowCell_lt_K hF hD n m
  obtain ⟨σ3, c1, hex1, hc1, hstd3, hst3⟩ := hK1 (ctxOf n m) P x hx rfl hm1 hP0 hP1 hb1 hb2 hb3
  have h8 : σ3.mem 8 = 0 := hst3.2.1
  obtain ⟨n1, m1, hn1, runA, hrep1, hzero1, hm1a, hm1b⟩ := phase1_to_emu emu A x hW3 hfit hlow hex1 h8
  obtain ⟨hst2, -, h9, h10, ⟨J, hJ, hJ1, hJ2⟩, -, -⟩ := id hst3
  obtain ⟨⟨h2, h3, h4, -⟩, -⟩ := id hst2
  have hn0n := LT.n0_le_n x
  have hn0m := LT.n0_le_2m x
  have hlen := dpWords_length_le hsizes x hx
  have hsz := (hsizes x hx).1
  have hkof := kof_le (s := n + m + 2) (by omega)
  have hWA : bA * (Nat.log2 (dpSize (dpInst x)) + 1) ≤ W - kof (n + m + 2) := by
    have : Nat.log2 (dpSize (dpInst x)) ≤ Nat.log2 (n + m + 2) :=
      log2_mono (by unfold dpSize; omega)
    have : bA * (Nat.log2 (dpSize (dpInst x)) + 1) ≤ bA * L := Nat.mul_le_mul_left _ (by omega)
    have : (bA + c0 + 200) * L = bA * L + c0 * L + 200 * L := by ring
    omega
  obtain ⟨tA, htA, vA, mA, hexA, -, D, hdec, hfam, hmaxD⟩ :=
    hA (n0 x) (dpInst x) (hdpValid x hx) (W - kof (n + m + 2)) hWA
  have hstg : stagedWords m σ3.mem = dpWords x := staged_eq (c := ctxOf n m) hst3
  have hexA' : exec A tA 0 (loadWords (W - kof (n + m + 2)) (stagedWords m σ3.mem)) = some (vA, mA) := by
    rw [hstg]; exact hexA
  have hc0W : c0 * L ≤ W := by
    have : (bA + c0 + 200) * L = bA * L + c0 * L + 200 * L := by ring
    omega
  have hbnd : ∀ a, 0 ≤ σ3.mem a ∧ σ3.mem a ≤ 2 ^ 20 * ((n + m + 2 : ℕ) : ℤ) := fun a => by
    have := hstd3.1 a
    refine ⟨this.1, this.2.trans ?_⟩
    show bOf n m ≤ _
    unfold bOf; push_cast
    omega
  have h9' : σ3.mem 9 ≤ 8 * ((n + m + 2 : ℕ) : ℤ) := by
    rw [h9]; have : (dpWords x).length ≤ 8 * (n + m + 2) := by omega
    exact_mod_cast this
  have h10' : σ3.mem 10 ≤ 8 * ((n + m + 2 : ℕ) : ℤ) := by
    rw [h10]; have : 3 * n0 x + 1 ≤ 8 * (n + m + 2) := by omega
    exact_mod_cast this
  have h11' : 2 ^ (σ3.mem 11).toNat ≤ 8 * (n + m + 2) := by
    rw [hJ]; simp only [Int.toNat_natCast]; omega
  obtain ⟨-, hrun⟩ := hE (Rpos P + 6) (Bcode P emu A) (codeAt_emu P emu A) W n m σ3.mem m1 hc0W hbnd
    h2 h3 h4 (Or.inl h8) h9' h10' h11' hrep1 hzero1 hm1a
  obtain ⟨t2, ht2, m2, steps2, hm2, hm2a, hm2b⟩ := hrun h8 tA vA mA hexA'
  have e9' : (σ3.mem 9).toNat = (dpWords x).length := by rw [h9]; exact Int.toNat_natCast _
  have e9 : (σ3.mem 9).toNat = 1 + (dpInput (dpInst x)).length := by
    rw [e9']; simp only [dpWords, List.length_cons]; ac_rfl
  have hout : ∀ i (h : i < (encDP D).length),
      (fun k : ℕ => (mA ((σ3.mem 9).toNat + k : ℕ)).toInt) i = (encDP D)[i] := by
    intro i hi
    have := hdec i hi
    simp only [e9]
    exact this
  obtain ⟨hstd4, hst4⟩ := hTm (ctxOf n m) x hx rfl hm1 σ3.mem D _ hstd3 hst3 hfam hout
  obtain ⟨σ5, c2, hex2, hc2, A', hdisj, hmaxA, hlenA, hout5⟩ :=
    hK2 (ctxOf n m) P x hx rfl hm1 hP0 hP2 hb4 hb5 hb6 D _ hstd4 hst4
  have hBw : bOf n m ≤ (limOf n m).word := by
    show bOf n m ≤ 4096 * bOf n m ^ 4
    have h1 : (1 : ℤ) ≤ bOf n m := by unfold bOf; omega
    have h3 : bOf n m ≤ bOf n m ^ 4 := by
      calc bOf n m = bOf n m ^ 1 := (pow_one _).symm
        _ ≤ bOf n m ^ 4 := pow_le_pow_right₀ h1 (by norm_num)
    linarith
  have hB1 : (1 : ℤ) ≤ bOf n m := by unfold bOf; omega
  have hbd4 : ∀ a, |mu4 m σ3.mem (fun k : ℕ => (mA ((σ3.mem 9).toNat + k : ℕ)).toInt) a| ≤
      (limOf n m).word := fun a => by
    have := hstd4.1 a
    change 0 ≤ mu4 m σ3.mem _ a ∧ mu4 m σ3.mem _ a ≤ bOf n m at this
    rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hBw' : bOf n m ≤ (ctxOf n m).lim.word := hBw
  obtain ⟨n2, m3, hn2, run2, hmem2, hσ5b, -, ha1', -, -, hneg2, hz2⟩ :=
    Comp.run_to_tail hex2 hfit (fun a ha => hm2 a ha) hbd4 hm2a
      (by rw [show cARG2 = -2 from rfl, hm2b, hm1b]; simp [wd])
      (by rw [abs_one]; linarith) (by simp; linarith)
  obtain ⟨m4, hex3, hag4⟩ := router_phase2 (P := P) (emu := emu) (A := A) hW3 (ha1'.trans hm2a) hz2
  have total := (runA.trans steps2).trans ((steps_B emu A run2).trans (steps_jump emu A hW3 hneg2))
  have hexec := exec_of_steps_exec total hex3
  refine ⟨n1 + t2 + (n2 + 1) + 3, ?_, true, m4, hexec, by simp [AugProblem], A', ?_, hdisj,
    fun h => hmaxA (hmaxD h)⟩
  · 
    have hn1' : 1 ≤ n := by
      obtain ⟨e, he⟩ : ∃ e, e ∈ x.edges := List.exists_mem_of_length_pos (by omega)
      have := e.1.isLt; omega
    have r1 : ramSteps P false c1 ≤ dispPos P false + frameSize P + 13 +
        2 * dispPos P false * (K1 * (m + 1) * (Nat.log 2 n + 1)) := by
      simp only [ramSteps, startCost, stepsPerStep]
      have := Nat.mul_le_mul_left (2 * dispPos P false) hc1
      exact Nat.add_le_add_left this _
    have r2 : ramSteps P false c2 ≤ dispPos P false + frameSize P + 13 +
        2 * dispPos P false * (K2 * (m + 1) * (Nat.log 2 n + 1)) := by
      simp only [ramSteps, startCost, stepsPerStep]
      have := Nat.mul_le_mul_left (2 * dispPos P false) hc2
      exact Nat.add_le_add_left this _
    have hT : T (n0 x) ((dpInst x).arcs.length + (dpInst x).bridges.length) ≤ Tenv T n m :=
      Tenv_le T hn0n hsz
    have rA : Ce * tA ≤ Ce * (CA * (Tenv T n m + 1)) :=
      Nat.mul_le_mul_left Ce (htA.trans (Nat.mul_le_mul_left CA (by omega)))
    have hJ2' : 2 ^ J ≤ 2 * n + 2 := le_trans hJ2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn0n) 2)
    have hJn : J ≤ Nat.log 2 n + 2 := J_le hn1' hJ2'
    have e10 : (σ3.mem 10).toNat = 3 * n0 x + 1 := by
      have : σ3.mem 10 = ((3 * n0 x + 1 : ℕ) : ℤ) := by rw [h10]; push_cast; rfl
      rw [this, Int.toNat_natCast]
    have e11 : (σ3.mem 11).toNat = J := by rw [hJ]; simp
    have rB : (σ3.mem 9).toNat + (σ3.mem 10).toNat * ((σ3.mem 11).toNat + 1) + Nat.log2 (n + m + 2) + 1
        ≤ (4 * m + 3) + (6 * m + 1) * (Nat.log 2 n + 3) + Nat.log2 (n + m + 2) + 1 := by
      rw [e10, e11]
      have : (3 * n0 x + 1) * (J + 1) ≤ (6 * m + 1) * (Nat.log 2 n + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      have : (σ3.mem 9).toNat ≤ 4 * m + 3 := by rw [e9']; omega
      omega
    have rC := Nat.mul_le_mul_left c0 rB
    have e : 2 * dispPos P false * ((K1 + K2) * (m + 1) * (Nat.log 2 n + 1)) =
        2 * dispPos P false * (K1 * (m + 1) * (Nat.log 2 n + 1)) +
          2 * dispPos P false * (K2 * (m + 1) * (Nat.log 2 n + 1)) := by ring
    unfold Xmain
    omega
  · intro i hi
    show (m4 ((1 + (augInput x).length + i : ℕ) : ℤ)).toInt = _
    have hcell : 1 + (augInput x).length + i = 3 * m + 2 + i := by rw [augInput_length]; ring
    have hlt : 3 * m + 2 + i < (limOf n m).space := by
      show 3 * m + 2 + i < 2 ^ kof (n + m + 2)
      have h2' := K_gt (n + m + 2)
      have : n + m + 2 ≤ (n + m + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
      have : (n + m + 2) ^ 3 ≤ 2 ^ 42 * (n + m + 2) ^ 3 := Nat.le_mul_of_pos_left _ (by positivity)
      have : i < 4 * (n + m) + 4 := lt_of_lt_of_le hi hlenA
      omega
    rw [hcell, hag4 _ (by unfold cD; omega), hmem2 _ hlt, toInt_wd (hfit.inRange (hσ5b.2 _))]
    exact hout5 i hi
end ForgetAlt.FA.Glue
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.Glue
open ThreeSumApsp.WordRam Light Light.Compiler ForgetAlt BergeMatching.Core ECL
open EndStatement (Instr exec loadWords)
def Cfin (P : Program) (K1 K2 Ce CA c0 : ℕ) : ℕ :=
  2 * (dispPos P false + frameSize P + 13) + 10 + 8 * dispPos P false * (K1 + K2) + Ce * CA +
    41 * c0 + ramSteps P false 100 + 6
theorem log2_le_aux {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    Nat.log2 (n + m + 2) ≤ Nat.log 2 n + m + 2 := by
  rw [log2_eq]
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : m < 2 ^ m := Nat.lt_two_pow_self
  have h3 : n + m + 2 < 2 ^ (Nat.log 2 n + m + 3) := by
    rw [show Nat.log 2 n + m + 3 = (Nat.log 2 n + 1) + m + 2 by ring, pow_add, pow_add]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    nlinarith
  have := Nat.log_lt_of_lt_pow (by omega) h3
  omega
theorem Xmain_le (P : Program) (K1 K2 Ce CA c0 : ℕ) (T : ℕ → ℕ → ℕ) {n m : ℕ} (hn : 2 ≤ n)
    (hm : 1 ≤ m) :
    Xmain P K1 K2 Ce CA c0 T n m ≤
      Cfin P K1 K2 Ce CA c0 * (Tenv T n m + m * Nat.log 2 n + 1) := by
  have hlg : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  set lg := Nat.log 2 n
  set X := m * lg
  set E := Tenv T n m
  set d := dispPos P false
  have hX1 : m ≤ X := Nat.le_mul_of_pos_right m hlg
  have hX2 : lg ≤ X := Nat.le_mul_of_pos_left lg hm
  have hX : 1 ≤ X := le_trans hm hX1
  have a1 : (m + 1) * (lg + 1) ≤ 4 * X := by
    have : (m + 1) * (lg + 1) = X + m + lg + 1 := by simp only [X]; ring
    omega
  have a2 : (6 * m + 1) * (lg + 3) ≤ 28 * X := by
    have : (6 * m + 1) * (lg + 3) = 6 * X + 18 * m + lg + 3 := by simp only [X]; ring
    omega
  have a3 : Nat.log2 (n + m + 2) ≤ 5 * X := by have := log2_le_aux hn hm; omega
  have t2 : 2 * d * ((K1 + K2) * (m + 1) * (lg + 1)) ≤ 8 * d * (K1 + K2) * X := by
    have := Nat.mul_le_mul_left (2 * d * (K1 + K2)) a1
    calc 2 * d * ((K1 + K2) * (m + 1) * (lg + 1)) = 2 * d * (K1 + K2) * ((m + 1) * (lg + 1)) := by ring
      _ ≤ 2 * d * (K1 + K2) * (4 * X) := this
      _ = 8 * d * (K1 + K2) * X := by ring
  have t4 : c0 * ((4 * m + 3) + (6 * m + 1) * (lg + 3) + Nat.log2 (n + m + 2) + 1) ≤
      41 * c0 * X := by
    have : (4 * m + 3) + (6 * m + 1) * (lg + 3) + Nat.log2 (n + m + 2) + 1 ≤ 41 * X := by omega
    calc _ ≤ c0 * (41 * X) := Nat.mul_le_mul_left c0 this
      _ = 41 * c0 * X := by ring
  have t3 : Ce * (CA * (E + 1)) = Ce * CA * E + Ce * CA := by ring
  unfold Xmain Cfin
  simp only [← show lg = Nat.log 2 n from rfl, ← show d = dispPos P false from rfl,
    ← show E = Tenv T n m from rfl]
  set K := 2 * (d + frameSize P + 13) + 10 + 8 * d * (K1 + K2) + Ce * CA + 41 * c0 +
    ramSteps P false 100 + 6 with hK
  have b1 : 8 * d * (K1 + K2) * X ≤ K * X := Nat.mul_le_mul_right X (by omega)
  have b2 : Ce * CA * E ≤ K * E := Nat.mul_le_mul_right E (by omega)
  have b3 : 41 * c0 * X ≤ K * X := Nat.mul_le_mul_right X (by omega)
  have e : K * (E + X + 1) = K * E + K * X + K := by ring
  rw [e]
  have b4 : 8 * d * (K1 + K2) * X + 41 * c0 * X ≤ K * X := by
    have : 8 * d * (K1 + K2) * X + 41 * c0 * X = (8 * d * (K1 + K2) + 41 * c0) * X := by ring
    rw [this]; exact Nat.mul_le_mul_right X (by omega)
  omega
theorem n_ge_two {n : ℕ} (x : AugInstance n) (hx : x.Valid) (hm : 1 ≤ x.edges.length) : 2 ≤ n := by
  obtain ⟨e, he⟩ : ∃ e, e ∈ x.edges := List.exists_mem_of_length_pos hm
  have hne := hx.1 e he
  by_contra h
  apply hne
  ext
  have h1 := e.1.isLt
  have h2 := e.2.1.isLt
  omega
theorem assemble {P : Program} (hP0 : P[0]? = some mainBody) (hP1 : P[1]? = some phase1Body)
    (hP2 : P[2]? = some phase2Body) (hF : frameSize P ≤ 2 ^ 20) (hD : dispPos P false ≤ 2 ^ 20)
    {bsIN bsCD bsABD bsPARSE bsMIE bsEMIT : List (ℕ × Stmt)}
    (hb1 : HasBodies P bsIN) (hb2 : HasBodies P bsCD) (hb3 : HasBodies P bsABD)
    (hb4 : HasBodies P bsPARSE) (hb5 : HasBodies P bsMIE) (hb6 : HasBodies P bsEMIT)
    {K1 K2 : ℕ} (hK1 : Ph1Spec bsIN bsCD bsABD K1) (hK2 : Ph2Spec bsPARSE bsMIE bsEMIT K2)
    (hTs : T_skip) (hTm : T_mu4) (hdpValid : M_dpValid) (hsizes : M_sizes)
    (emu : List Instr → ℕ → List Instr) (hEMU : S_EMU emu)
    (T : ℕ → ℕ → ℕ) (A : List Instr) (bA CA : ℕ) :
    ∃ (B : List Instr) (b C : ℕ), ∀ mx : Bool,
      DPRunsWithin mx A bA (fun N I => CA * (T N (I.arcs.length + I.bridges.length) + 1)) →
        AugRunsWithin mx B b
          (fun n x => C * (Tenv T n x.edges.length + x.edges.length * Nat.log 2 n + 1)) := by
  obtain ⟨Ce, c0, hE⟩ := hEMU A
  refine ⟨Bcode P emu A, bA + c0 + 200, Cfin P K1 K2 Ce CA c0, fun mx hA => ?_⟩
  intro n x hx W hW
  rcases Nat.eq_zero_or_pos x.edges.length with hm | hm
  · have hW' : 200 * (Nat.log2 (augSize x) + 1) ≤ W :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hW
    obtain ⟨t, ht, hsol⟩ := case_skip hP0 hP1 hTs hF hD emu A mx x hx hm hW'
    refine ⟨t, le_trans ht ?_, hsol⟩
    have : ramSteps P false 100 + 6 ≤ Cfin P K1 K2 Ce CA c0 := by unfold Cfin; omega
    exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  · obtain ⟨t, ht, hsol⟩ := case_main hP0 hP1 hP2 hF hD hb1 hb2 hb3 hb4 hb5 hb6 hK1 hK2 hTm
      hdpValid hsizes emu A hE T bA CA mx hA x hx hm hW
    exact ⟨t, le_trans ht (Xmain_le P K1 K2 Ce CA c0 T (n_ge_two x hx hm) hm), hsol⟩
end ForgetAlt.FA.Glue
end
section
set_option autoImplicit false
namespace ForgetAlt.FA.Glue
open Light ForgetAlt
def lookupBody (bs : List (ℕ × Stmt)) (i : ℕ) : Stmt :=
  ((bs.find? (fun p => p.1 == i)).map (·.2)).getD .skip
def progOf (bs : List (ℕ × Stmt)) : Program := (List.range 100).map (lookupBody bs)
theorem find_key {bs : List (ℕ × Stmt)} (hnd : (bs.map Prod.fst).Nodup) {p : ℕ × Stmt}
    (hp : p ∈ bs) : bs.find? (fun q => q.1 == p.1) = some p := by
  induction bs with
  | nil => simp at hp
  | cons q bs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with h | h
    · subst h; simp
    · have hne : q.1 ≠ p.1 := by
        intro e; apply hnd.1; rw [e]; exact List.mem_map_of_mem h
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hnd.2 h
theorem progOf_get {bs : List (ℕ × Stmt)} (hnd : (bs.map Prod.fst).Nodup) {p : ℕ × Stmt}
    (hp : p ∈ bs) (hlt : p.1 < 100) : (progOf bs)[p.1]? = some p.2 := by
  simp only [progOf, List.getElem?_map, List.getElem?_range hlt, Option.map_some]
  simp [lookupBody, find_key hnd hp]
theorem hasBodies_of {bs sub : List (ℕ × Stmt)} (hnd : (bs.map Prod.fst).Nodup)
    (hsub : ∀ p ∈ sub, p ∈ bs) (hr : ∀ p ∈ sub, p.1 < 100) : HasBodies (progOf bs) sub :=
  fun p hp => progOf_get hnd (hsub p hp) (hr p hp)
end ForgetAlt.FA.Glue
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.IN
open Light ECL ForgetAlt BergeMatching.Core
def mcE : Expr → ℕ
  | .const n => n
  | .var _ => 0
  | .op _ a b => max (mcE a) (mcE b)
  | .load a => mcE a
theorem cle_of_mc {B : ℤ} (hB : 2048 ≤ B) : ∀ e : Expr, mcE e ≤ 2048 → e.eclCLe B
  | .const n, h => by simp only [mcE] at h; simp only [Expr.eclCLe]; omega
  | .var _, _ => trivial
  | .op _ a b, h => by
      simp only [mcE] at h
      exact ⟨cle_of_mc hB a (by omega), cle_of_mc hB b (by omega)⟩
  | .load a, h => by simp only [mcE] at h; exact cle_of_mc hB a h
def okE (e : Expr) : Bool := e.faOK && decide (mcE e ≤ 2048)
theorem safeE {c : Ctx} {σ : State} (hPB : PB c.B σ) {e : Expr} (h : okE e = true) :
    e.Safe c.lim σ := by
  simp only [okE, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Expr.safe hPB c.hl e h.1 (cle_of_mc c.B_ge e h.2)
def okC : Cond → Bool
  | .lt a b => okE a && okE b
  | .eq a b => okE a && okE b
theorem safeC {c : Ctx} {σ : State} (hPB : PB c.B σ) {cd : Cond} (h : okC cd = true) :
    cd.Safe c.lim σ := by
  cases cd with
  | lt a b =>
    simp only [okC, Bool.and_eq_true] at h
    exact ⟨safeE hPB h.1, safeE hPB h.2⟩
  | eq a b =>
    simp only [okC, Bool.and_eq_true] at h
    exact ⟨safeE hPB h.1, safeE hPB h.2⟩
theorem _root_.ForgetAlt.FA.PB.setl {B : ℤ} {σ : State} (h : PB B σ) (x : ℕ) {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ B) :
    PB B ⟨Function.update σ.loc x v, σ.mem⟩ :=
  ⟨locs_update h.1 x h0 h1, h.2⟩
theorem _root_.ForgetAlt.FA.PB.setm {B : ℤ} {σ : State} (h : PB B σ) (a : ℕ) {v : ℤ} (h0 : 0 ≤ v) (h1 : v ≤ B) :
    PB B ⟨σ.loc, Function.update σ.mem a v⟩ :=
  ⟨h.1, MB.store h.2 a h0 h1⟩
theorem _root_.ForgetAlt.FA.PB.withMem {B : ℤ} {σ : State} (h : PB B σ) {μ : ℕ → ℤ} (hμ : MB B μ) :
    PB B ⟨σ.loc, μ⟩ := ⟨h.1, hμ⟩
section steps
variable {c : Ctx} {P : Program} {d : ℕ}
theorem E_set {σ : State} {x : ℕ} {e : Expr} {T : ℕ} {Q : State → Prop} (hPB : PB c.B σ)
    (h : okE e = true) (hT : e.cost + 1 ≤ T)
    (hQ : Q ⟨Function.update σ.loc x (e.val σ), σ.mem⟩) : Ends c.lim P d (.set x e) σ T Q :=
  Ends.set' (safeE hPB h) hT hQ
theorem E_wr {σ : State} {r : ℕ} {e v : Expr} {i : ℕ} {T : ℕ} {Q : State → Prop} (hr : r < 64)
    (hPB : PB c.B σ) (h4 : σ.mem 4 = (BASE c.m : ℤ)) (he : okE (A r e) = true)
    (hv : okE v = true) (hi : e.val σ = i) (hiB : (i : ℤ) ≤ c.B)
    (hT : (A r e).cost + v.cost + 1 ≤ T)
    (hQ : Q ⟨σ.loc, Function.update σ.mem (cell c.m r i) (v.val σ)⟩) :
    Ends c.lim P d (wr r e v) σ T Q := by
  have haddr := val_A h4 r e i hi
  refine Ends.store' (safeE hPB he) (safeE hPB hv) (by rw [haddr]; exact c.addr hr hiB) hT ?_
  rw [haddr, Int.toNat_natCast]; exact hQ
theorem E_sth {σ : State} {h : ℕ} {v : Expr} {T : ℕ} {Q : State → Prop}
    (hPB : PB c.B σ) (hh : okE (C h) = true) (hv : okE v = true) (hT : 1 + v.cost + 1 ≤ T)
    (hQ : Q ⟨σ.loc, Function.update σ.mem h (v.val σ)⟩) :
    Ends c.lim P d (.store (C h) v) σ T Q := by
  have hh' : h ≤ 2048 := by
    simp only [okE, Bool.and_eq_true, decide_eq_true_eq, mcE, C] at hh; exact hh.2
  refine Ends.store' (safeE hPB hh) (safeE hPB hv) ?_ (by simpa [C, Expr.cost] using hT) ?_
  · show c.lim.Addr ((h : ℕ) : ℤ)
    exact c.addr_lt (by have := c.B_ge; omega)
  · show Q ⟨σ.loc, Function.update σ.mem ((h : ℕ) : ℤ).toNat (v.val σ)⟩
    rw [Int.toNat_natCast]; exact hQ
theorem E_ite {σ : State} {cd : Cond} {s₁ s₂ : Stmt} {T : ℕ} {Q : State → Prop} (T' : ℕ)
    (hPB : PB c.B σ) (h : okC cd = true) (h₁ : cd.Holds σ → Ends c.lim P d s₁ σ T' Q)
    (h₂ : ¬ cd.Holds σ → Ends c.lim P d s₂ σ T' Q) (hT : cd.cost + 1 + T' ≤ T) :
    Ends c.lim P d (.ite cd s₁ s₂) σ T Q :=
  Ends.ite' T' (safeC hPB h) h₁ h₂ hT
theorem E_setv {σ : State} {x : ℕ} {e : Expr} {v : ℤ} {T : ℕ} {Q : State → Prop}
    (hPB : PB c.B σ) (h : okE e = true) (hv : e.val σ = v) (hT : e.cost + 1 ≤ T)
    (hQ : Q ⟨Function.update σ.loc x v, σ.mem⟩) : Ends c.lim P d (.set x e) σ T Q :=
  Ends.set' (safeE hPB h) hT (by rw [hv]; exact hQ)
theorem E_wrv {σ : State} {r : ℕ} {e v : Expr} {i : ℕ} {w : ℤ} {T : ℕ} {Q : State → Prop}
    (hr : r < 64) (hPB : PB c.B σ) (h4 : σ.mem 4 = (BASE c.m : ℤ)) (he : okE (A r e) = true)
    (hv : okE v = true) (hi : e.val σ = i) (hiB : (i : ℤ) ≤ c.B) (hw : v.val σ = w)
    (hT : (A r e).cost + v.cost + 1 ≤ T)
    (hQ : Q ⟨σ.loc, Function.update σ.mem (cell c.m r i) w⟩) :
    Ends c.lim P d (wr r e v) σ T Q :=
  E_wr hr hPB h4 he hv hi hiB hT (by rw [hw]; exact hQ)
theorem E_sthv {σ : State} {h : ℕ} {v : Expr} {w : ℤ} {T : ℕ} {Q : State → Prop}
    (hPB : PB c.B σ) (hh : okE (C h) = true) (hv : okE v = true) (hw : v.val σ = w)
    (hT : 1 + v.cost + 1 ≤ T)
    (hQ : Q ⟨σ.loc, Function.update σ.mem h w⟩) :
    Ends c.lim P d (.store (C h) v) σ T Q :=
  E_sth hPB hh hv hT (by rw [hw]; exact hQ)
theorem E_wrw {σ : State} {r : ℕ} {e v : Expr} {i : ℕ} {w : ℤ} {T : ℕ} {Q : State → Prop}
    (hr : r < 64) (hPB : PB c.B σ) (h4 : σ.mem 4 = (BASE c.m : ℤ)) (he : okE (A r e) = true)
    (hv : okE v = true) (hi : e.val σ = i) (hiB : (i : ℤ) ≤ c.B) (hw : v.val σ = w)
    (hw0 : 0 ≤ w) (hwB : w ≤ c.B) (hT : (A r e).cost + v.cost + 1 ≤ T)
    (hQ : PB c.B ⟨σ.loc, Function.update σ.mem (cell c.m r i) w⟩ →
      Function.update σ.mem (cell c.m r i) w 4 = (BASE c.m : ℤ) →
      Q ⟨σ.loc, Function.update σ.mem (cell c.m r i) w⟩) :
    Ends c.lim P d (wr r e v) σ T Q :=
  E_wrv hr hPB h4 he hv hi hiB hw hT (hQ (hPB.setm _ hw0 hwB)
    (by rw [Function.update_of_ne (by have := @cell_ge c.m r i; omega)]; exact h4))
end steps
theorem val_rdE2 {l μ : ℕ → ℤ} {m : ℕ} (h4 : μ 4 = (BASE m : ℤ)) (r : ℕ) (e : Expr) (i : ℕ)
    (hi : e.val ⟨l, μ⟩ = i) : (rdE r e).val ⟨l, μ⟩ = ar m μ r i := val_rdE h4 r e i hi
theorem ar_upd {m r r' i j : ℕ} (hr : r < 64) (hr' : r' < 64) (μ : ℕ → ℤ) (v : ℤ) :
    ar m (Function.update μ (cell m r i) v) r' j = if r' = r ∧ j = i then v else ar m μ r' j := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; exact ar_update_same _ _
  · exact ar_update_ne hr hr' _ _ (by tauto)
theorem upd_cell_hdr {m r i a : ℕ} (ha : a < 200) (μ : ℕ → ℤ) (v : ℤ) :
    Function.update μ (cell m r i) v a = μ a := by
  rw [Function.update_of_ne]; have := @cell_ge m r i; omega
theorem _root_.ForgetAlt.FA.Same.arr {c : Ctx} {hs rs : List ℕ} {μ μ' : ℕ → ℤ}
    (h : Same c hs rs (fun _ => False) μ μ') (hhs : ∀ a ∈ hs, a < 200) (hrs : ∀ r ∈ rs, r < 64)
    {r : ℕ} (hr : r < 64) (hrn : r ∉ rs) (i : ℕ) : ar c.m μ' r i = ar c.m μ r i := by
  apply h
  · intro hm; have := hhs _ hm; have := @cell_ge c.m r i; omega
  · intro r' hr' i' he
    have := cell_inj hr (hrs r' hr') he
    exact hrn (this.1 ▸ hr')
  · exact id
theorem upd_cell_lt {m r i a : ℕ} (ha : a < 7 * m + 200) (μ : ℕ → ℤ) (v : ℤ) :
    Function.update μ (cell m r i) v a = μ a := by
  rw [Function.update_of_ne]; have := @cell_ge m r i; omega
theorem _root_.ForgetAlt.FA.Same.low {c : Ctx} {hs rs : List ℕ} {μ μ' : ℕ → ℤ}
    (h : Same c hs rs (fun _ => False) μ μ') {a : ℕ} (ha : a ∉ hs) (ha2 : a < 7 * c.m + 200) :
    μ' a = μ a := by
  apply h a ha
  · intro r _ i he; have := @cell_ge c.m r i; omega
  · exact id
theorem _root_.ForgetAlt.FA.Same.hdr {c : Ctx} {hs rs : List ℕ} {μ μ' : ℕ → ℤ}
    (h : Same c hs rs (fun _ => False) μ μ') {a : ℕ} (ha : a ∉ hs) (ha2 : a < 200) :
    μ' a = μ a := by
  apply h a ha
  · intro r _ i he; have := @cell_ge c.m r i; omega
  · exact id
theorem _root_.ForgetAlt.FA.Same.wid {c : Ctx} {hs rs hs' rs' : List ℕ} {μ μ' : ℕ → ℤ}
    (h : Same c hs rs (fun _ => False) μ μ') (hh : hs ⊆ hs') (hr : rs ⊆ rs') :
    Same c hs' rs' (fun _ => False) μ μ' := h.mono hh hr (fun _ h => h)
theorem SpecP0.call {c : Ctx} {P : Program} {h : ℕ} {body : Stmt} {args : List ℤ}
    {Pre : (ℕ → ℤ) → Prop} {T : (ℕ → ℤ) → ℕ} {Post : (ℕ → ℤ) → (ℕ → ℤ) → ℤ → Prop}
    (hs : SpecP0 c P h body args Pre T Post) {d : ℕ} {σ : State} {p : ℕ} {argsE : List Expr} {x : ℕ}
    {Q : State → Prop} {TT : ℕ}
    (hp : P[p]? = some body) (hd : d + 1 + h ≤ c.lim.depth) (hd' : d < c.lim.depth)
    (hsafe : ∀ e ∈ argsE, e.Safe c.lim σ) (hvals : argsE.map (·.val σ) = args)
    (hargs : ∀ a ∈ args, 0 ≤ a ∧ a ≤ c.B) (hstd : MB c.B σ.mem) (hpre : Pre σ.mem)
    (hQ : ∀ μ' r, MB c.B μ' → 0 ≤ r → r ≤ c.B → Post σ.mem μ' r →
      Q ⟨Function.update σ.loc x r, μ'⟩)
    (hT : (argsE.map Expr.cost).sum + 3 + T σ.mem ≤ TT) :
    Ends c.lim P d (.call p (C 0 :: argsE) x) σ TT Q := by
  have := hs hargs (d + 1) σ.mem hd hstd hpre
  have hv : (C 0 :: argsE).map (·.val σ) = 0 :: args := by simp [hvals, C, Expr.val]
  rw [← hv] at this
  have hsafe' : ∀ e ∈ C 0 :: argsE, e.Safe c.lim σ := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · show ((0 : ℕ) : ℤ) ≤ c.lim.word
      have := c.B4; have := c.B_ge; push_cast; omega
    · exact hsafe e he
  refine Ends.call' (T σ.mem) hsafe' hp hd' (Ends.mono' this le_rfl ?_) ?_
  · rintro σ' ⟨h1, h2, h3, h4⟩
    exact hQ _ _ h1 h2 h3 h4
  · simp only [List.map_cons, List.sum_cons, C, Expr.cost]; omega
theorem flat3_len {α : Type} (f g h : α → ℤ) (l : List α) :
    (l.flatMap (fun e => [f e, g e, h e])).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]; simp; ring
theorem flat3_get {α : Type} (f g h : α → ℤ) (l : List α) (j : ℕ) (hj : j < l.length) :
    (l.flatMap (fun e => [f e, g e, h e])).getD (3 * j) 0 = f l[j] ∧
    (l.flatMap (fun e => [f e, g e, h e])).getD (3 * j + 1) 0 = g l[j] ∧
    (l.flatMap (fun e => [f e, g e, h e])).getD (3 * j + 2) 0 = h l[j] := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    rcases j with _ | j
    · simp
    · simp only [List.length_cons] at hj
      have := ih j (by omega)
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [show 3 * (j + 1) = 3 * j + 3 by ring, show 3 * j + 3 + 1 = 3 * j + 1 + 3 by ring,
        show 3 * j + 3 + 2 = 3 * j + 2 + 3 by ring]
      simp only [List.getD_eq_getElem?_getD] at this ⊢
      rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp),
        List.getElem?_append_right (by simp)]
      simpa using this
section raw
variable {n : ℕ} (x : AugInstance n)
theorem initMem_0 : initMem x 0 = n := by simp [initMem, memOf]
theorem initMem_1 : initMem x 1 = x.edges.length := by simp [initMem, memOf, augInput]
theorem initMem_edge (j : ℕ) (hj : j < x.edges.length) :
    initMem x (2 + 3 * j) = ((x.edges[j].1 : ℕ) : ℤ) ∧
    initMem x (3 + 3 * j) = ((x.edges[j].2.1 : ℕ) : ℤ) ∧
    initMem x (4 + 3 * j) = (if x.edges[j].2.2 then 1 else 0) := by
  have := flat3_get (fun e : Fin n × Fin n × Bool => ((e.1 : ℕ) : ℤ))
    (fun e => ((e.2.1 : ℕ) : ℤ)) (fun e => if e.2.2 then 1 else 0) x.edges j hj
  simp only [initMem, memOf, augInput]
  rw [show 2 + 3 * j = 3 * j + 1 + 1 by ring, show 3 + 3 * j = 3 * j + 1 + 1 + 1 by ring,
    show 4 + 3 * j = 3 * j + 2 + 1 + 1 by ring]
  simp only [List.getD_cons_succ]
  exact this
theorem initMem_big (a : ℕ) (ha : 3 * x.edges.length + 2 ≤ a) : initMem x a = 0 := by
  simp only [initMem, memOf, augInput]
  rw [List.getD_eq_default]
  simp only [List.length_cons, flat3_len]; omega
end raw
end ForgetAlt.FA.IN
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.IN
open Light ECL ForgetAlt BergeMatching.Core
def AL (r : ℕ) (e : Expr) : Expr := addE (addE (V 2) (C r)) (mulE (C 64) e)
def wrL (r : ℕ) (e v : Expr) : Stmt := .store (AL r e) v
def body11 : Stmt :=
  .seq (.set 1 (hdE 1)) <|
  .seq (.set 2 (addE (mulE (C 7) (V 1)) (C 200))) <|
  .seq (forL 3 (C 0) (V 1)
     (.seq (wrL 0 (V 3) (ldE (addE (C 2) (mulE (C 3) (V 3)))))
     (.seq (wrL 1 (V 3) (ldE (addE (C 3) (mulE (C 3) (V 3)))))
           (wrL 2 (V 3) (ldE (addE (C 4) (mulE (C 3) (V 3)))))))) <|
  .seq (.store (C 2) (hdE 0)) <|
  .seq (.store (C 3) (V 1)) <|
  .store (C 4) (V 2)
def EdgeAt (c : Ctx) (x : AugInstance c.n) (μ : ℕ → ℤ) (j : ℕ) : Prop :=
  ∀ hj : j < x.edges.length, ar c.m μ 0 j = ((x.edges[j].1 : ℕ) : ℤ) ∧
    ar c.m μ 1 j = ((x.edges[j].2.1 : ℕ) : ℤ) ∧ ar c.m μ 2 j = if x.edges[j].2.2 then 1 else 0
def CopyOK (c : Ctx) (x : AugInstance c.n) (μ : ℕ → ℤ) : Prop :=
  μ 2 = c.n ∧ μ 3 = x.edges.length ∧ μ 4 = BASE c.m ∧ ∀ j, EdgeAt c x μ j
theorem EdgeAt.frame {c : Ctx} {x : AugInstance c.n} {μ μ' : ℕ → ℤ} {j : ℕ} (h : EdgeAt c x μ j)
    (h0 : ar c.m μ' 0 j = ar c.m μ 0 j) (h1 : ar c.m μ' 1 j = ar c.m μ 1 j)
    (h2 : ar c.m μ' 2 j = ar c.m μ 2 j) : EdgeAt c x μ' j := by
  intro hj; rw [h0, h1, h2]; exact h hj
section
variable {c : Ctx} {P : Program} {d : ℕ}
theorem E_wrL {σ : State} {r : ℕ} {e v : Expr} {i : ℕ} {w : ℤ} {T : ℕ} {Q : State → Prop}
    (hr : r < 64) (hPB : PB c.B σ) (h2 : σ.loc 2 = (BASE c.m : ℤ)) (he : okE (AL r e) = true)
    (hv : okE v = true) (hi : e.val σ = i) (hiB : (i : ℤ) ≤ c.B) (hw : v.val σ = w)
    (hT : (AL r e).cost + v.cost + 1 ≤ T)
    (hQ : Q ⟨σ.loc, Function.update σ.mem (cell c.m r i) w⟩) :
    Ends c.lim P d (wrL r e v) σ T Q := by
  have haddr : (AL r e).val σ = (cell c.m r i : ℤ) := by
    simp only [AL, val_add, val_V, val_C, val_mul, h2, hi, cell]; push_cast; ring
  refine Ends.store' (safeE hPB he) (safeE hPB hv) (by rw [haddr]; exact c.addr hr hiB) hT ?_
  rw [haddr, Int.toNat_natCast, hw]; exact hQ
end
def I11 (c : Ctx) (x : AugInstance c.n) (μ0 : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 3 = j ∧ σ.loc 1 = c.m ∧ σ.loc 2 = BASE c.m ∧ σ.loc 0 = 0 ∧ PB c.B σ ∧
    Same c [] [0, 1, 2] (fun _ => False) μ0 σ.mem ∧ ∀ j' < j, EdgeAt c x σ.mem j'
theorem spec11 (c : Ctx) (x : AugInstance c.n) (hm : c.m = x.edges.length) (P : Program) :
    SpecP0 c P 0 body11 [] (fun μ => μ = initMem x) (fun _ => 100 * (c.m + 1))
      (fun μ μ' _ => CopyOK c x μ' ∧ Same c [2, 3, 4] [0, 1, 2] (fun _ => False) μ μ') := by
  intro _ d μ _ hMB hpre
  subst hpre
  beta_reduce
  have hB := c.hB
  have hB0 := c.B_nonneg
  have hPB0 : PB c.B ⟨frame [0], initMem x⟩ := ⟨fun y => by simp [frame_zero, hB0], hMB⟩
  unfold body11
  refine Ends.seq' 3 (100 * (c.m + 1) - 3) (E_setv hPB0 rfl
    (show (hdE 1).val _ = (c.m : ℤ) by simp [initMem_1, hm]) (by decide) ?_) (by omega)
  have hPB1 := hPB0.setl 1 (v := (c.m : ℤ)) (by positivity) (by omega)
  refine Ends.seq' 7 (100 * (c.m + 1) - 10) (E_setv hPB1 rfl
    (show (addE (mulE (C 7) (V 1)) (C 200)).val _ = (BASE c.m : ℤ) by simp [BASE])
    (by decide) ?_) (by omega)
  have hPB2 := hPB1.setl 2 (v := (BASE c.m : ℤ)) (by positivity) (by simp [BASE]; omega)
  refine Ends.seq' (100 * (c.m + 1) - 30) 20 ?_ (by omega)
  refine Ends.forL' 0 c.m (Nat.zero_le _) (I11 c x (initMem x)) (fun _ => 60)
    (safeE hPB2 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · 
    refine ⟨by simp, by simp, by simp, by simp [frame_zero], hPB2.setl 3 le_rfl hB0,
      Same.refl _ _ _ _ _, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  · intro j σ' _ _ hI
    exact ⟨hI.1, trivial, by simp [hI.2.1]⟩
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    obtain ⟨h3, h1, h2, h0, hPB, hsame, hdone⟩ := hI
    have hjB : (j : ℤ) ≤ c.B := by push_cast; omega
    have hjm : j < x.edges.length := by omega
    obtain ⟨g1, g2, g3⟩ := initMem_edge x j hjm
    have hlow : ∀ a, a < 7 * c.m + 200 → σ'.mem a = initMem x a := fun a ha =>
      hsame.low (by simp) ha
    refine Ends.seq' 20 40 (E_wrL (by norm_num) hPB h2 rfl rfl (by simp [h3]) hjB
      (show (ldE (addE (C 2) (mulE (C 3) (V 3)))).val σ' = ((x.edges[j].1 : ℕ) : ℤ) by
        simp only [ldE, Expr.val, val_add, val_C, val_mul, val_V, h3]
        rw [show ((2 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) * (j : ℤ) = ((2 + 3 * j : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast, hlow _ (by omega), g1])
      (by decide) ?_) (by omega)
    have hPB' := hPB.setm (cell c.m 0 j) (v := ((x.edges[j].1 : ℕ) : ℤ)) (by positivity)
      (by have := x.edges[j].1.isLt; have := c.hB; push_cast; omega)
    refine Ends.seq' 20 20 (E_wrL (by norm_num) hPB' h2 rfl rfl (by simp [h3]) hjB
      (show (ldE (addE (C 3) (mulE (C 3) (V 3)))).val _ = ((x.edges[j].2.1 : ℕ) : ℤ) by
        simp only [ldE, Expr.val, val_add, val_C, val_mul, val_V, h3]
        rw [show ((3 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) * (j : ℤ) = ((3 + 3 * j : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast, upd_cell_lt (by omega), hlow _ (by omega), g2])
      (by decide) ?_) (by omega)
    have hPB'' := hPB'.setm (cell c.m 1 j) (v := ((x.edges[j].2.1 : ℕ) : ℤ)) (by positivity)
      (by have := x.edges[j].2.1.isLt; have := c.hB; push_cast; omega)
    refine E_wrL (by norm_num) hPB'' h2 rfl rfl (by simp [h3]) hjB
      (show (ldE (addE (C 4) (mulE (C 3) (V 3)))).val _ = (if x.edges[j].2.2 then 1 else 0) by
        simp only [ldE, Expr.val, val_add, val_C, val_mul, val_V, h3]
        rw [show ((4 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) * (j : ℤ) = ((4 + 3 * j : ℕ) : ℤ) by push_cast; ring,
          Int.toNat_natCast, upd_cell_lt (by omega), upd_cell_lt (by omega), hlow _ (by omega), g3])
      (by decide) ?_
    refine ⟨h3, ?_⟩
    refine ⟨by simp, by simp [h1], by simp [h2], by simp [h0],
      (hPB''.setm (cell c.m 2 j) (v := (if x.edges[j].2.2 then 1 else 0)) (by split_ifs <;> norm_num)
        (by split_ifs <;> omega)).setl 3 (by positivity) (by push_cast; omega), ?_, ?_⟩
    · exact hsame.trans ((Same.store_arr (by simp) _ _).trans
        ((Same.store_arr (by simp) _ _).trans (Same.store_arr (by simp) _ _)))
    · intro j' hj'
      by_cases hjj : j' = j
      · subst hjj
        intro _
        simp only [ar_upd (show 2 < 64 by norm_num) (show 0 < 64 by norm_num),
          ar_upd (show 2 < 64 by norm_num) (show 1 < 64 by norm_num),
          ar_upd (show 2 < 64 by norm_num) (show 2 < 64 by norm_num),
          ar_upd (show 1 < 64 by norm_num) (show 0 < 64 by norm_num),
          ar_upd (show 1 < 64 by norm_num) (show 1 < 64 by norm_num),
          ar_upd (show 0 < 64 by norm_num) (show 0 < 64 by norm_num)]
        simp
      · refine (hdone j' (by omega)).frame ?_ ?_ ?_ <;>
        simp only [ar_upd (show 2 < 64 by norm_num) (show 0 < 64 by norm_num),
          ar_upd (show 2 < 64 by norm_num) (show 1 < 64 by norm_num),
          ar_upd (show 2 < 64 by norm_num) (show 2 < 64 by norm_num),
          ar_upd (show 1 < 64 by norm_num) (show 0 < 64 by norm_num),
          ar_upd (show 1 < 64 by norm_num) (show 1 < 64 by norm_num),
          ar_upd (show 1 < 64 by norm_num) (show 2 < 64 by norm_num),
          ar_upd (show 0 < 64 by norm_num) (show 0 < 64 by norm_num),
          ar_upd (show 0 < 64 by norm_num) (show 1 < 64 by norm_num),
          ar_upd (show 0 < 64 by norm_num) (show 2 < 64 by norm_num), hjj] <;> simp
  · 
    intro σ' hI
    obtain ⟨_, h1, h2, h0, hPB, hsame, hdone⟩ := hI
    have hn0 : σ'.mem 0 = c.n := by rw [hsame.low (by simp) (by omega), initMem_0]
    refine Ends.seq' 4 16 (E_sthv hPB rfl rfl (show (hdE 0).val σ' = c.n by simp [hn0])
      (by decide) ?_) (by omega)
    have hPB' := hPB.setm 2 (v := (c.n : ℤ)) (by positivity) (by omega)
    refine Ends.seq' 4 12 (E_sthv hPB' rfl rfl (show (V 1).val _ = c.m by simp [h1])
      (by decide) ?_) (by omega)
    have hPB'' := hPB'.setm 3 (v := (c.m : ℤ)) (by positivity) (by omega)
    refine E_sthv hPB'' rfl rfl (show (V 2).val _ = BASE c.m by simp [h2]) (by decide) ?_
    have hPB3 := hPB''.setm 4 (v := (BASE c.m : ℤ)) (by positivity) (by simp [BASE]; omega)
    refine ⟨hPB3.2, by simp [h0], by simp [h0, hB0], ⟨by simp, by simp [hm], by simp, fun j => ?_⟩, ?_⟩
    · by_cases hj : j < c.m
      · refine (hdone j hj).frame ?_ ?_ ?_ <;>
        simp only [ar_update_hdr (show 4 < 7 * c.m + 200 by omega),
          ar_update_hdr (show 3 < 7 * c.m + 200 by omega),
          ar_update_hdr (show 2 < 7 * c.m + 200 by omega)]
      · intro hj'; omega
    · exact (hsame.wid (by simp) (by simp)).trans ((Same.store_hdr (by simp) _ _).trans
        ((Same.store_hdr (by simp) _ _).trans (Same.store_hdr (by simp) _ _)))
  · 
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, Expr.cost, Nat.sub_zero]
    omega
end ForgetAlt.FA.IN
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.IN
open ForgetAlt BergeMatching.Core ForgetAlt.FA
variable {n : ℕ}
theorem idxOf_append_new {acc : List (Fin n)} {v : Fin n} (h : v ∉ acc) :
    (acc ++ [v]).idxOf v = acc.length := by
  induction acc with
  | nil => simp
  | cons a acc ih =>
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, List.idxOf_cons, List.length_cons]
    have : (a == v) = false := by simp [Ne.symm h.1]
    rw [this, cond_false, ih h.2]
theorem addV_of_mem {acc : List (Fin n)} {v : Fin n} (h : v ∈ acc) : addV acc v = acc := by
  simp [addV, h]
theorem addV_of_not_mem {acc : List (Fin n)} {v : Fin n} (h : v ∉ acc) : addV acc v = acc ++ [v] := by
  simp [addV, h]
theorem addV_nodup {acc : List (Fin n)} (h : acc.Nodup) (v : Fin n) : (addV acc v).Nodup := by
  by_cases hv : v ∈ acc
  · rw [addV_of_mem hv]; exact h
  · rw [addV_of_not_mem hv, List.nodup_append]; simp [h, hv]
    intro a ha he; exact hv (he ▸ ha)
theorem addV_len (acc : List (Fin n)) (v : Fin n) : (addV acc v).length ≤ acc.length + 1 := by
  by_cases hv : v ∈ acc
  · rw [addV_of_mem hv]; omega
  · rw [addV_of_not_mem hv]; simp
def pre (x : AugInstance n) (j : ℕ) : List (Fin n) :=
  ((x.edges.take j).flatMap (fun e => [e.1, e.2.1])).foldl addV []
theorem pre_zero (x : AugInstance n) : pre x 0 = [] := by simp [pre]
theorem pre_succ (x : AugInstance n) (j : ℕ) (hj : j < x.edges.length) :
    pre x (j + 1) = addV (addV (pre x j) x.edges[j].1) x.edges[j].2.1 := by
  simp only [pre, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.flatMap_append, List.foldl_append, List.flatMap_singleton, List.foldl_cons, List.foldl_nil]
theorem pre_len (x : AugInstance n) (j : ℕ) : (pre x j).length ≤ 2 * j := by
  induction j with
  | zero => simp [pre_zero]
  | succ j ih =>
    by_cases hj : j < x.edges.length
    · rw [pre_succ x j hj]
      have := addV_len (addV (pre x j) x.edges[j].1) x.edges[j].2.1
      have := addV_len (pre x j) x.edges[j].1
      omega
    · simp only [pre] at ih ⊢
      rw [List.take_of_length_le (by omega)] at ih ⊢
      omega
theorem pre_nodup (x : AugInstance n) (j : ℕ) : (pre x j).Nodup := by
  induction j with
  | zero => simp [pre_zero]
  | succ j ih =>
    by_cases hj : j < x.edges.length
    · rw [pre_succ x j hj]; exact addV_nodup (addV_nodup ih _) _
    · simp only [pre] at ih ⊢
      rw [List.take_of_length_le (by omega)] at ih ⊢
      exact ih
theorem pre_m (x : AugInstance n) : pre x x.edges.length = vertsOf x := by
  simp [pre, vertsOf, endpts]
theorem vertsOf_nodup (x : AugInstance n) : (vertsOf x).Nodup := by
  rw [← pre_m]; exact pre_nodup x _
theorem n0_le (x : AugInstance n) : n0 x ≤ 2 * x.edges.length := by
  unfold n0; rw [← pre_m]; exact pre_len x _
theorem il_eq (x : AugInstance n) (i : Fin (n0 x)) : il x i = (vertsOf x)[i.1]'i.2 := rfl
theorem rl_inj (x : AugInstance n) {u v : Fin n} (hu : u ∈ vertsOf x) (h : rl x u = rl x v) :
    u = v := (List.idxOf_inj hu).mp h
theorem edge_mem (x : AugInstance n) (j : ℕ) (hj : j < x.edges.length) :
    x.edges[j].1 ∈ vertsOf x ∧ x.edges[j].2.1 ∈ vertsOf x :=
  mem_vertsOf_of_edge (List.getElem_mem hj)
theorem rl_lt' (x : AugInstance n) (j : ℕ) (hj : j < x.edges.length) :
    rl x x.edges[j].1 < n0 x ∧ rl x x.edges[j].2.1 < n0 x :=
  ⟨rl_lt (edge_mem x j hj).1, rl_lt (edge_mem x j hj).2⟩
theorem x0_len (x : AugInstance n) : (x0 x).edges.length = x.edges.length := by
  simp [x0]
theorem x0_get (x : AugInstance n) (j : ℕ) (hj : j < (x0 x).edges.length) :
    ((x0 x).edges[j].1 : ℕ) = rl x (x.edges[j]'(by rwa [x0_len] at hj)).1 ∧
    ((x0 x).edges[j].2.1 : ℕ) = rl x (x.edges[j]'(by rwa [x0_len] at hj)).2.1 ∧
    (x0 x).edges[j].2.2 = (x.edges[j]'(by rwa [x0_len] at hj)).2.2 := by
  simp [x0]
theorem x0_getElem? (x : AugInstance n) (j : ℕ) (hj : j < x.edges.length) :
    ∃ d, (x0 x).edges[j]? = some d ∧ (d.1 : ℕ) = rl x x.edges[j].1 ∧
      (d.2.1 : ℕ) = rl x x.edges[j].2.1 ∧ d.2.2 = x.edges[j].2.2 := by
  have hj' : j < (x0 x).edges.length := by rw [x0_len]; exact hj
  exact ⟨_, List.getElem?_eq_getElem hj', x0_get x j hj'⟩
theorem x0_getElem?_none (x : AugInstance n) (j : ℕ) (hj : x.edges.length ≤ j) :
    (x0 x).edges[j]? = none := by
  rw [List.getElem?_eq_none]; rw [x0_len]; exact hj
theorem xu_lo (x : AugInstance n) (j : ℕ) (hj : j < x.edges.length) :
    xu x j = rl x x.edges[j].1 ∧ xv x j = rl x x.edges[j].2.1 ∧ xm x j = x.edges[j].2.2 := by
  obtain ⟨d, hd, h1, h2, h3⟩ := x0_getElem? x j hj
  simp only [xu, xv, xm, hd]
  exact ⟨h1, h2, h3⟩
theorem xu_hi (x : AugInstance n) (u r : ℕ) (hr : r < 2) :
    xu x (x.edges.length + 2 * u + r) = (if r = 0 then 2 * n0 x else n0 x + u) ∧
    xv x (x.edges.length + 2 * u + r) = (if r = 0 then n0 x + u else u) ∧
    xm x (x.edges.length + 2 * u + r) = decide (r = 1) := by
  have hn := x0_getElem?_none x (x.edges.length + 2 * u + r) (by omega)
  have e1 : x.edges.length + 2 * u + r - x.edges.length = 2 * u + r := by omega
  have e2 : (2 * u + r) / 2 = u := by omega
  have e3 : (2 * u + r) % 2 = r := by omega
  simp only [xu, xv, xm, hn, e1, e2, e3]
  interval_cases r <;> simp
theorem xp_lo (x : AugInstance n) (j : ℕ) (hj : j < x.edges.length) : xp x j := Or.inl hj
theorem xp_hi (x : AugInstance n) (u r : ℕ) (hr : r < 2) (hu : u < n0 x) :
    xp x (x.edges.length + 2 * u + r) ↔ isFree x u := by
  have e1 : (x.edges.length + 2 * u + r - x.edges.length) / 2 = u := by omega
  simp only [xp, e1, mE]
  constructor
  · rintro (h | ⟨_, h⟩)
    · omega
    · exact h
  · intro h; exact Or.inr ⟨by omega, h⟩
theorem xuv_lt (x : AugInstance n) (e : ℕ) (he : e < mE x) :
    xu x e < 2 * n0 x + 1 ∧ xv x e < 2 * n0 x + 1 := by
  by_cases hm : e < x.edges.length
  · obtain ⟨h1, h2, _⟩ := xu_lo x e hm
    have := rl_lt' x e hm
    rw [h1, h2]; omega
  · have hmE : e < x.edges.length + 2 * n0 x := he
    obtain ⟨u, r, hr, rfl⟩ : ∃ u r, r < 2 ∧ e = x.edges.length + 2 * u + r :=
      ⟨(e - x.edges.length) / 2, (e - x.edges.length) % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    obtain ⟨h1, h2, _⟩ := xu_hi x u r hr
    rw [h1, h2]
    split_ifs <;> omega
theorem neutral_iff {V : Type} {G : SimpleGraph V} (M : G.Subgraph) (v : V) :
    IsNeutral M v ↔ ∀ w, ¬ M.Adj v w := by
  constructor
  · intro h w hw
    exact h _ (SimpleGraph.Subgraph.mem_edgeSet.mpr hw) (Sym2.mem_mk_left v w)
  · intro h e he hv
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.Subgraph.mem_edgeSet] at he
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact h b he
      · exact h a he.symm
theorem M0_adj (x : AugInstance n) (a b : Fin (n0 x)) :
    (M0 x).Adj a b ↔ a ≠ b ∧ ∃ (j : ℕ) (hj : j < x.edges.length), x.edges[j].2.2 = true ∧
      (((a : ℕ) = rl x x.edges[j].1 ∧ (b : ℕ) = rl x x.edges[j].2.1) ∨
       ((b : ℕ) = rl x x.edges[j].1 ∧ (a : ℕ) = rl x x.edges[j].2.1)) := by
  show (x0 x).matchGraph.Adj a b ↔ _
  simp only [AugInstance.matchGraph, SimpleGraph.fromRel_adj]
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨e, he, hf, h1, h2⟩ | ⟨e, he, hf, h1, h2⟩)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hj' : j < x.edges.length := by rwa [x0_len] at hj
      obtain ⟨g1, g2, g3⟩ := x0_get x j hj
      refine ⟨j, hj', by rw [← g3]; exact hf, Or.inl ⟨?_, ?_⟩⟩
      · rw [← h1, g1]
      · rw [← h2, g2]
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      have hj' : j < x.edges.length := by rwa [x0_len] at hj
      obtain ⟨g1, g2, g3⟩ := x0_get x j hj
      refine ⟨j, hj', by rw [← g3]; exact hf, Or.inr ⟨?_, ?_⟩⟩
      · rw [← h1, g1]
      · rw [← h2, g2]
  · rintro ⟨j, hj, hf, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · have hj' : j < (x0 x).edges.length := by rw [x0_len]; exact hj
      obtain ⟨g1, g2, g3⟩ := x0_get x j hj'
      refine Or.inl ⟨_, List.getElem_mem hj', by rw [g3]; exact hf, ?_, ?_⟩
      · ext; rw [g1, h1]
      · ext; rw [g2, h2]
    · have hj' : j < (x0 x).edges.length := by rw [x0_len]; exact hj
      obtain ⟨g1, g2, g3⟩ := x0_get x j hj'
      refine Or.inr ⟨_, List.getElem_mem hj', by rw [g3]; exact hf, ?_, ?_⟩
      · ext; rw [g1, h1]
      · ext; rw [g2, h2]
theorem rl_ne (x : AugInstance n) (hV : x.Valid) (j : ℕ) (hj : j < x.edges.length) :
    rl x x.edges[j].1 ≠ rl x x.edges[j].2.1 := by
  intro h
  exact hV.1 _ (List.getElem_mem hj) (rl_inj x (edge_mem x j hj).1 h)
theorem isFree_iff (x : AugInstance n) (hV : x.Valid) (v : ℕ) (hv : v < n0 x) :
    isFree x v ↔ ∀ j (hj : j < x.edges.length), x.edges[j].2.2 = true →
      v ≠ rl x x.edges[j].1 ∧ v ≠ rl x x.edges[j].2.1 := by
  unfold isFree
  constructor
  · rintro ⟨_, h⟩ j hj hf
    rw [neutral_iff] at h
    have hne := rl_ne x hV j hj
    obtain ⟨l1, l2⟩ := rl_lt' x j hj
    constructor
    · rintro rfl
      exact h ⟨_, l2⟩ ((M0_adj x _ _).mpr ⟨fun he => hne (congrArg Fin.val he), j, hj, hf,
        Or.inl ⟨rfl, rfl⟩⟩)
    · rintro rfl
      exact h ⟨_, l1⟩ ((M0_adj x _ _).mpr ⟨fun he => hne (congrArg Fin.val he).symm, j, hj, hf,
        Or.inr ⟨rfl, rfl⟩⟩)
  · intro h
    refine ⟨hv, (neutral_iff _ _).mpr fun w hw => ?_⟩
    obtain ⟨_, j, hj, hf, (⟨h1, _⟩ | ⟨_, h2⟩)⟩ := (M0_adj x _ _).mp hw
    · exact (h j hj hf).1 h1
    · exact (h j hj hf).2 h2
end ForgetAlt.FA.IN
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace ForgetAlt.FA.IN
open Light ECL ForgetAlt BergeMatching.Core
def RelInv (c : Ctx) (acc : List (Fin c.n)) (μ : ℕ → ℤ) : Prop :=
  μ 16 = acc.length ∧ acc.Nodup ∧
  (∀ v : Fin c.n, ar c.m μ 3 v = if v ∈ acc then (acc.idxOf v : ℤ) + 1 else 0) ∧
  ∀ i (h : i < acc.length), ar c.m μ 4 i = ((acc[i] : ℕ) : ℤ)
def body13 : Stmt :=
  .ite (.eq (rdE 3 (V 1)) (C 0))
    (.seq (.set 2 (hdE 16)) <|
     .seq (wr 3 (V 1) (addE (V 2) (C 1))) <|
     .seq (wr 4 (V 2) (V 1)) <|
     .store (C 16) (addE (V 2) (C 1)))
    .skip
theorem spec13 (c : Ctx) (v : Fin c.n) (acc : List (Fin c.n)) (P : Program) :
    SpecP c P 0 body13 [((v : ℕ) : ℤ)] (fun μ => RelInv c acc μ ∧ acc.length ≤ 2 * c.m)
      (fun _ => 80) (fun μ μ' _ => RelInv c (addV acc v) μ' ∧
        Same c [16] [3, 4] (fun _ => False) μ μ') := by
  intro hargs d μ _ hstd hpre
  beta_reduce
  obtain ⟨⟨r16, rnd, rrel, rinv⟩, hlen⟩ := hpre
  have hB := c.hB
  have hB0 := c.B_nonneg
  have hvn := v.isLt
  have hPB0 : PB c.B ⟨frame [0, ((v : ℕ) : ℤ)], μ⟩ :=
    ⟨frame_bnd _ (by
      intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact ⟨le_rfl, hB0⟩
      · exact ⟨by positivity, by omega⟩) hB0, hstd.1⟩
  have hl1 : (frame [0, ((v : ℕ) : ℤ)]) 1 = ((v : ℕ) : ℤ) := rfl
  have hl0 : (frame [0, ((v : ℕ) : ℤ)]) 0 = 0 := rfl
  unfold body13
  refine E_ite 50 hPB0 rfl ?_ ?_ (by decide)
  · intro hc
    have hc' : ar c.m μ 3 v = 0 := by
      simpa [Cond.Holds, val_rdE (σ := ⟨frame [0, ((v : ℕ) : ℤ)], μ⟩) hstd.2 3 (V 1) v (by simp [hl1])] using hc
    have hvn' : v ∉ acc := by
      intro hm; rw [rrel v, if_pos hm] at hc'; omega
    refine Ends.seq' 3 47 (E_setv hPB0 rfl (show (hdE 16).val _ = (acc.length : ℤ) by simp [r16])
      (by decide) ?_) (by omega)
    have hPB1 := hPB0.setl 2 (v := (acc.length : ℤ)) (by positivity) (by omega)
    refine Ends.seq' 14 33 (E_wrv (by norm_num) hPB1 hstd.2 rfl rfl
      (show (V 1).val _ = ((v : ℕ) : ℕ) by simp [hl1]) (by omega)
      (show (addE (V 2) (C 1)).val _ = (acc.length : ℤ) + 1 by simp) (by decide) ?_) (by omega)
    have hPB2 := hPB1.setm (cell c.m 3 v) (v := (acc.length : ℤ) + 1) (by positivity) (by omega)
    have h4 : Function.update μ (cell c.m 3 v) ((acc.length : ℤ) + 1) 4 = BASE c.m := by
      rw [upd_cell_hdr (by norm_num)]; exact hstd.2
    refine Ends.seq' 14 19 (E_wrv (by norm_num) hPB2 h4 rfl rfl
      (show (V 2).val _ = ((acc.length : ℕ) : ℤ) by simp) (by omega)
      (show (V 1).val _ = ((v : ℕ) : ℤ) by simp [hl1]) (by decide) ?_) (by omega)
    have hPB3 := hPB2.setm (cell c.m 4 acc.length) (v := ((v : ℕ) : ℤ)) (by positivity) (by omega)
    refine E_sthv hPB3 rfl rfl (show (addE (V 2) (C 1)).val _ = (acc.length : ℤ) + 1 by simp)
      (by decide) ?_
    have hPB4 := hPB3.setm 16 (v := (acc.length : ℤ) + 1) (by positivity) (by omega)
    dsimp only
    refine ⟨⟨hPB4.2, ?_⟩, by simp [hl0], by simp [hl0, hB0], ?_, ?_⟩
    · rw [Function.update_of_ne (by norm_num), upd_cell_hdr (by norm_num), h4]
    · rw [addV_of_not_mem hvn']
      refine ⟨by simp, ?_, fun u => ?_, fun i hi => ?_⟩
      · rw [List.nodup_append]; simp [rnd, hvn']
        intro a ha he; exact hvn' (he ▸ ha)
      · simp only [ar, Function.update_apply, cell_inj]
        rw [show cell c.m 3 u = BASE c.m + 3 + 64 * u from rfl]
        by_cases huv : u = v
        · subst huv
          simp only [List.mem_append, List.mem_singleton, or_true, if_true, idxOf_append_new hvn']
          simp [cell, BASE]
          intro _ _; omega
        · have hne : (u : ℕ) ≠ v := fun h => huv (Fin.ext h)
          have e1 : BASE c.m + 3 + 64 * (u : ℕ) ≠ 16 := by simp [BASE]; omega
          have e2 : BASE c.m + 3 + 64 * (u : ℕ) ≠ cell c.m 4 acc.length := by simp [cell]; omega
          have e3 : BASE c.m + 3 + 64 * (u : ℕ) ≠ cell c.m 3 v := by simp [cell]; omega
          simp only [e1, e2, e3, if_false]
          have := rrel u
          simp only [ar] at this
          rw [show cell c.m 3 u = BASE c.m + 3 + 64 * u from rfl] at this
          rw [this]
          by_cases hu : u ∈ acc
          · simp [hu, List.idxOf_append_of_mem hu]
          · simp [hu, huv]
      · simp only [List.length_append, List.length_singleton] at hi
        rw [ar_update_hdr (by omega)]
        rw [ar_upd (by norm_num) (by norm_num), ar_upd (by norm_num) (by norm_num)]
        by_cases hia : i = acc.length
        · subst hia; simp
        · simp only [hia, and_false, if_false, show ¬ ((4 : ℕ) = 3) by norm_num, false_and]
          rw [rinv i (by omega), List.getElem_append_left]
    · exact (Same.store_arr (by simp) _ _).trans ((Same.store_arr (by simp) _ _).trans
        (Same.store_hdr (by simp) _ _))
  · intro hc
    have hc' : ar c.m μ 3 v ≠ 0 := by
      simpa [Cond.Holds, val_rdE (σ := ⟨frame [0, ((v : ℕ) : ℤ)], μ⟩) hstd.2 3 (V 1) v (by simp [hl1])] using hc
    have hvm : v ∈ acc := by
      by_contra hm; rw [rrel v, if_neg hm] at hc'; exact hc' rfl
    refine Ends.skip' ⟨hstd, by simp [hl0], by simp [hl0, hB0], ?_, Same.refl _ _ _ _ _⟩
    rw [addV_of_mem hvm]; exact ⟨r16, rnd, rrel, rinv⟩
def body12 : Stmt :=
  .seq (.store (C 16) (C 0))
    (forL 1 (C 0) (hdE 3)
      (.seq (.call 13 [C 0, rdE 0 (V 1)] 2) (.call 13 [C 0, rdE 1 (V 1)] 2)))
def I12 (c : Ctx) (x : AugInstance c.n) (μ0 : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  σ.loc 1 = j ∧ σ.loc 0 = 0 ∧ PB c.B σ ∧ σ.mem 4 = BASE c.m ∧
    RelInv c (pre x j) σ.mem ∧ Same c [16] [3, 4] (fun _ => False) μ0 σ.mem
theorem spec12 (c : Ctx) (x : AugInstance c.n) (hm : c.m = x.edges.length) (P : Program)
    (hP13 : P[13]? = some body13) :
    SpecP c P 1 body12 [] (fun μ => CopyOK c x μ ∧ ∀ i, ar c.m μ 3 i = 0)
      (fun _ => 300 * (c.m + 1)) (fun μ μ' _ => RelInv c (vertsOf x) μ' ∧
        Same c [16] [3, 4] (fun _ => False) μ μ') := by
  intro _ d μ hd hstd hpre
  beta_reduce
  obtain ⟨⟨c2, c3, c4, cE⟩, hz⟩ := hpre
  have hB := c.hB
  have hB0 := c.B_nonneg
  have hPB0 : PB c.B ⟨frame [0], μ⟩ := ⟨fun y => by simp [frame_zero, hB0], hstd.1⟩
  unfold body12
  refine Ends.seq' 4 (300 * (c.m + 1) - 4) (E_sthv hPB0 rfl rfl (show (C 0).val _ = 0 by simp)
    (by decide) ?_) (by omega)
  have hPB1 := hPB0.setm 16 (v := 0) le_rfl hB0
  have h41 : Function.update μ 16 0 4 = BASE c.m := by
    rw [Function.update_of_ne (by norm_num)]; exact hstd.2
  refine Ends.forL' 0 c.m (Nat.zero_le _) (I12 c x μ) (fun _ => 200)
    (safeE hPB1 rfl) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp, by simp [frame_zero], hPB1.setl 1 le_rfl hB0, h41, ?_,
      Same.store_hdr (by simp) _ _⟩
    rw [pre_zero]
    refine ⟨by simp, List.nodup_nil, fun v => ?_, fun i hi => absurd hi (by simp)⟩
    simp only [List.not_mem_nil, if_false]
    rw [ar_update_hdr (by omega)]; exact hz v
  · intro j σ' _ _ hI
    obtain ⟨h1, _, hPB, _, _, hsame⟩ := hI
    refine ⟨h1, safeE hPB rfl, ?_⟩
    rw [val_hdE, hsame.hdr (by simp) (by norm_num), c3, hm]
  · intro j σ' _ hj _
    exact c.small_word (by push_cast; omega)
  · intro j σ' _ hj hI
    obtain ⟨h1, h0, hPB, h4, hrel, hsame⟩ := hI
    have hjm : j < x.edges.length := by omega
    obtain ⟨g1, g2, _⟩ := cE j hjm
    have a0 : ar c.m σ'.mem 0 j = ((x.edges[j].1 : ℕ) : ℤ) := by
      rw [hsame.arr (by simp) (by simp) (by norm_num) (by simp) j, g1]
    have a1 : ar c.m σ'.mem 1 j = ((x.edges[j].2.1 : ℕ) : ℤ) := by
      rw [hsame.arr (by simp) (by simp) (by norm_num) (by simp) j, g2]
    have hlen := pre_len x j
    refine Ends.seq' 100 100 ((spec13 c x.edges[j].1 (pre x j) P).call hP13 (by omega) (by omega)
      (fun e he => by simp only [List.mem_singleton] at he; subst he; exact safeE hPB rfl)
      (by simp [val_rdE h4 0 (V 1) j (by simp [h1]), a0])
      (by intro a ha; simp only [List.mem_singleton] at ha; subst ha
          exact ⟨by positivity, by have := x.edges[j].1.isLt; omega⟩)
      ⟨hPB.2, h4⟩ ⟨hrel, by omega⟩ ?_ (by simp [rdE, A, hdE, C, V, addE, mulE, Expr.cost])) (by omega)
    intro μ' r hstd' hr0 hrB ⟨hrel', hsame2⟩
    have hPB' : PB c.B ⟨Function.update σ'.loc 2 r, μ'⟩ := ⟨locs_update hPB.1 2 hr0 hrB, hstd'.1⟩
    have a1' : ar c.m μ' 1 j = ((x.edges[j].2.1 : ℕ) : ℤ) := by
      rw [hsame2.arr (by simp) (by simp) (by norm_num) (by simp) j, a1]
    have hl1 : (Function.update σ'.loc 2 r) 1 = j := by simp [h1]
    have hlen' := addV_len (pre x j) x.edges[j].1
    refine Ends.mono' ((spec13 c x.edges[j].2.1 (addV (pre x j) x.edges[j].1) P).call hP13
      (by omega) (by omega)
      (fun e he => by simp only [List.mem_singleton] at he; subst he; exact safeE hPB' rfl)
      (by simp [val_rdE (σ := ⟨Function.update σ'.loc 2 r, μ'⟩) hstd'.2 1 (V 1) j (by simp [h1]), a1'])
      (by intro a ha; simp only [List.mem_singleton] at ha; subst ha
          exact ⟨by positivity, by have := x.edges[j].2.1.isLt; omega⟩)
      hstd' ⟨hrel', by omega⟩ ?_ (by simp [rdE, A, hdE, C, V, addE, mulE, Expr.cost])) le_rfl
      (fun σ'' h => h)
    intro μ'' r' hstd'' hr0' hrB' ⟨hrel'', hsame3⟩
    refine ⟨by simp [h1], ?_⟩
    refine ⟨by simp, by simp [h0], ⟨locs_update (locs_update hPB.1 2 hr0 hrB) 2 hr0' hrB' |>
      fun h => locs_update h 1 (by positivity) (by push_cast; omega), hstd''.1⟩, hstd''.2, ?_,
      hsame.trans (hsame2.trans hsame3)⟩
    rw [pre_succ x j hjm]; exact hrel''
  · intro σ' hI
    obtain ⟨_, h0, hPB, h4, hrel, hsame⟩ := hI
    refine ⟨⟨hPB.2, h4⟩, by simp [h0], by simp [h0, hB0], ?_, ?_⟩
    · rw [hm, pre_m] at hrel; exact hrel
    · exact hsame
  · simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, C, V, hdE, Expr.cost, Nat.sub_zero]
    omega
end ForgetAlt.FA.IN
end
section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ForgetAlt.FA.IN
open ForgetAlt BergeMatching.Core ForgetAlt.FA
variable {n : ℕ} (x : AugInstance n)
def inc (i e : ℕ) : Prop := xp x e ∧ (xu x e = i ∨ xv x e = i)
open Classical in
noncomputable def Lst (i j : ℕ) : List ℕ := (List.range j).filter (fun e => decide (inc x i e))
noncomputable def cnt (i j : ℕ) : ℕ := (Lst x i j).length
noncomputable def deg (i : ℕ) : ℕ := cnt x i (mE x)
noncomputable def S (i : ℕ) : ℕ := ∑ i' ∈ Finset.range i, deg x i'
open Classical in
theorem Lst_succ (i j : ℕ) : Lst x i (j + 1) = Lst x i j ++ (if inc x i j then [j] else []) := by
  unfold Lst
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : inc x i j <;> simp [h]
open Classical in
theorem cnt_succ (i j : ℕ) : cnt x i (j + 1) = cnt x i j + if inc x i j then 1 else 0 := by
  unfold cnt; rw [Lst_succ]; split_ifs <;> simp
theorem cnt_le (i j : ℕ) : cnt x i j ≤ j := by
  unfold cnt Lst
  exact (List.length_filter_le _ _).trans (by simp)
theorem cnt_mono (i : ℕ) {j j' : ℕ} (h : j ≤ j') : cnt x i j ≤ cnt x i j' := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => rw [cnt_succ]; split_ifs <;> omega
theorem cnt_lt_deg {i j : ℕ} (hj : j < mE x) (hi : inc x i j) : cnt x i j < deg x i := by
  have h1 := cnt_succ x i j
  rw [if_pos hi] at h1
  have h2 := cnt_mono x i (show j + 1 ≤ mE x by omega)
  unfold deg; omega
theorem cnt_le_deg (i : ℕ) {j : ℕ} (hj : j ≤ mE x) : cnt x i j ≤ deg x i := cnt_mono x i hj
open Classical in
theorem sum_inc_le (N e : ℕ) :
    ∑ i ∈ Finset.range N, (if inc x i e then 1 else 0) ≤ 2 := by
  calc ∑ i ∈ Finset.range N, (if inc x i e then 1 else 0)
      ≤ ∑ i ∈ Finset.range N, ((if xu x e = i then 1 else 0) + (if xv x e = i then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases h : inc x i e
        · rw [if_pos h]
          rcases h.2 with h' | h' <;> simp [h']
        · rw [if_neg h]; positivity
    _ = (if xu x e ∈ Finset.range N then 1 else 0) + (if xv x e ∈ Finset.range N then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    _ ≤ 2 := by split_ifs <;> norm_num
theorem sum_cnt_le (N M : ℕ) : ∑ i ∈ Finset.range N, cnt x i M ≤ 2 * M := by
  induction M with
  | zero => simp [cnt, Lst]
  | succ M ih =>
    simp only [cnt_succ, Finset.sum_add_distrib]
    have := sum_inc_le x N M
    omega
theorem S_succ (i : ℕ) : S x (i + 1) = S x i + deg x i := by
  unfold S; rw [Finset.sum_range_succ]
theorem S_mono {i i' : ℕ} (h : i ≤ i') : S x i ≤ S x i' := by
  unfold S
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)
theorem S_le (N : ℕ) : S x N ≤ 2 * mE x := sum_cnt_le x N (mE x)
theorem deg_le (i : ℕ) : deg x i ≤ mE x := cnt_le x i _
theorem Lst_nodup (i j : ℕ) : (Lst x i j).Nodup := (List.nodup_range).filter _
theorem mem_Lst (i j e : ℕ) : e ∈ Lst x i j ↔ e < j ∧ inc x i e := by
  unfold Lst; simp [List.mem_filter]
end ForgetAlt.FA.IN
end


