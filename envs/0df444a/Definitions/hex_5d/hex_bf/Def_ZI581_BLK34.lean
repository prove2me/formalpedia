-- Prove2me | Definitions.hex_5d.hex_bf.Def_ZI581_BLK34
-- name    : ZI581_BLK34
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:57:23.86377+00:00
-- url     : https://prove2.me/theorems/5dbfb621-1fac-46ca-bd45-235808e111cb
-- title:
--   Zamir reduction library: BLK34
-- statement:
--   Library chunk: verified Freivalds test blocks ($B(Cw)=Qw$ and $B(Cw)=w$ for independent uniform vectors), the mathematics of Gauss–Jordan elimination, the verified Gauss–Jordan inversion block (output $W^{-1}$, or $0$ when $W$ is singular) and the specification of inverter statements.
-- source:
--   Or Zamir, Worst-Case to Average-Case Reductions for Basic Linear Algebra (STOC 2027 submission #581), Section 2 (Proposition 2.1, Lemmas 2.2-2.5, Theorem 1.1)

import Mathlib
import Definitions.hex_89.hex_7a.Def_ZI581_BLK2

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def freivM {m : ℕ} (B C Q : Matrix (Fin m) (Fin m) F) : ℕ → PMF Bool
  | 0 => PMF.pure true
  | k + 1 => (unifM (F := F) m 1).bind fun W =>
      (freivM B C Q k).map fun b => decide (B * (C * W) = Q * W) && b
theorem unifM_col (m : ℕ) : (unifM (F := F) m 1) =
    (PMF.uniformOfFintype (Fin m → F)).map (fun w => replicateCol (Fin 1) w) := by
  ext W
  rw [PMF.map_apply, tsum_eq_single (fun i => W i 0)]
  · have hW : W = replicateCol (Fin 1) (fun i => W i 0) := by
      ext i j; fin_cases j; rfl
    rw [if_pos hW]
    simp only [unifM, PMF.uniformOfFintype_apply]
    congr 2
    exact_mod_cast Fintype.card_congr
      ((Equiv.arrowCongr (Equiv.refl (Fin m)) (Equiv.funUnique (Fin 1) F)))
  · intro w hw
    rw [if_neg]
    intro h
    apply hw
    funext i
    rw [h]; rfl
theorem freivM_eq {m : ℕ} (B C Q : Matrix (Fin m) (Fin m) F) (k : ℕ) :
    freivM B C Q k = freiv B C Q k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [freivM, freiv]
    rw [unifM_col, PMF.bind_map, ih]
    congr 1
    funext w
    simp only [Function.comp_apply, ← replicateCol_mulVec, replicateCol_inj]
theorem freivId_eq {m : ℕ} (B C : Matrix (Fin m) (Fin m) F) (k : ℕ) :
    freivId B C k = freiv B C 1 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [freivId, freiv, ih, one_mulVec]
theorem wr_col_zero (m : ℕ) (mem : ℤ → F) (base x : ℤ) :
    wr m 1 mem base 0 x = if base ≤ x ∧ x < base + m then 0 else mem x := by
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hi : (x - base).toNat < m := by omega
    have key := wr_addr m 1 mem base 0 ⟨(x - base).toNat, hi⟩ 0
    have e : base + ((1 : ℕ) : ℤ) * (((⟨(x - base).toNat, hi⟩ : Fin m) : ℕ) : ℤ)
        + (((0 : Fin 1) : ℕ) : ℤ) = x := by
      simp only [Fin.val_zero, Nat.cast_one, Nat.cast_zero, one_mul, add_zero]
      omega
    rw [e] at key
    rw [key]; rfl
  · apply wr_out; push_cast; omega
theorem AS_eq {s t : AS F} (h1 : s.reg = t.reg) (h2 : s.ireg = t.ireg) (h3 : s.mem = t.mem) :
    s = t := by
  cases s; cases t; simp_all
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def chkTail (rm rf : ℕ) : Stmt F :=
  .seq (eqB rm rOne (rB 14) (rB 15) 121)
    (.seq (.ifLe 121 rZero (.ins (.iset0 rf)) .skip) (.ins (.iset0 121)))
noncomputable def chkBody (rm sB sC rf : ℕ) (s3 : Stmt F) : Stmt F :=
  .seq (sampleB rm rOne (rB 12)) (.seq (mulB rm rm rOne sC (rB 12) (rB 13))
    (.seq (mulB rm rm rOne sB (rB 13) (rB 14)) (.seq s3 (chkTail rm rf))))
noncomputable def chkClean (rm : ℕ) : Stmt F :=
  .seq (zeroB rm rOne (rB 12)) (.seq (zeroB rm rOne (rB 13)) (.seq (zeroB rm rOne (rB 14))
    (.seq (zeroB rm rOne (rB 15)) (.ins (.iset0 120)))))
noncomputable def checkG (rm rcnt sB sC rf : ℕ) (s3 : Stmt F) : Stmt F :=
  .seq (.ins (.iset0 rf)) (.seq (.ins (.iinc rf))
    (.seq (.forUp 120 rcnt (chkBody rm sB sC rf s3)) (chkClean rm)))
def SS (st : AS F) (rf : ℕ) (b : Bool) (j : ℤ) (M : ℤ → F) : AS F :=
  ⟨st.reg, Function.update (Function.update st.ireg rf (if b then 1 else 0)) 120 j, M⟩
def TT (st : AS F) (rf : ℕ) (b : Bool) : AS F :=
  { st with ireg := Function.update st.ireg rf (if b then 1 else 0) }
def OutW (Z m x : ℤ) : Prop :=
  (x < 12 * Z ∨ 12 * Z + m ≤ x) ∧ (x < 13 * Z ∨ 13 * Z + m ≤ x) ∧
  (x < 14 * Z ∨ 14 * Z + m ≤ x) ∧ (x < 15 * Z ∨ 15 * Z + m ≤ x)
def Good (Z m : ℤ) (mem0 M : ℤ → F) : Prop := ∀ x, OutW Z m x → M x = mem0 x
structure Hyp (ly : Lay) (st : AS F) (rm rf m : ℕ) : Prop where
  hL : LayOK ly st
  hT : TZ 100 125 st
  hR : ∀ g ∈ chkRegions, RZ ly g st
  hrm : rm < 100
  hrf : 125 ≤ rf
  hm : st.ireg rm = m
  hmZ : m ≤ ly.Z
section core
variable {ly : Lay} {st : AS F} {rm rf m : ℕ}
theorem SS_ireg (H : Hyp ly st rm rf m) (b : Bool) (j : ℤ) (M : ℤ → F) (x : ℕ) (hx : x < 120) :
    (SS st rf b j M).ireg x = st.ireg x := by
  have := H.hrf
  simp only [SS, Function.update_apply]
  rw [if_neg (by omega), if_neg (by omega)]
theorem SS_TZ (H : Hyp ly st rm rf m) (b : Bool) (j : ℤ) (M : ℤ → F) :
    TZ 100 120 (SS st rf b j M) := by
  intro x h1 h2
  rw [SS_ireg H b j M x (by omega)]
  exact ⟨(H.hT x h1 (by omega)).1, (H.hT x h1 (by omega)).2⟩
theorem SS_rm (H : Hyp ly st rm rf m) (b : Bool) (j : ℤ) (M : ℤ → F) :
    (SS st rf b j M).ireg rm = m := by
  rw [SS_ireg H b j M rm (by have := H.hrm; omega)]; exact H.hm
theorem SS_one (H : Hyp ly st rm rf m) (b : Bool) (j : ℤ) (M : ℤ → F) :
    (SS st rf b j M).ireg rOne = ((1 : ℕ) : ℤ) := by
  rw [SS_ireg H b j M rOne (by norm_num), H.hL.get rOne (by simp [constRegs, rOne])]; simp
theorem SS_rB (H : Hyp ly st rm rf m) (b : Bool) (j : ℤ) (M : ℤ → F) (k : ℕ) (hk : k < 40) :
    (SS st rf b j M).ireg (rB k) = (k : ℤ) * ly.Z := by
  rw [SS_ireg H b j M (rB k) (by simp [rB]; omega), H.hL.get (rB k) (mem_constRegs_rB k hk),
    env_rB ly k hk]; push_cast; ring
theorem SS_ireg_reg (H : Hyp ly st rm rf m) (b : Bool) (j : ℤ) (M : ℤ → F) (x : ℕ) (hx : x < 100) :
    (SS st rf b j M).ireg x = st.ireg x := SS_ireg H b j M x (by omega)
theorem SS_mem (b : Bool) (j : ℤ) (M M' : ℤ → F) :
    ({ SS st rf b j M with mem := M' } : AS F) = SS st rf b j M' := rfl
theorem disj_out {bX : ℤ} {len : ℕ} (H : Hyp ly st rm rf m) (hO : Outside ly bX len chkRegions)
    (k : ℕ) (hk : k ∈ chkRegions) : Disj bX len ((k : ℤ) * ly.Z) (m * 1) := by
  have h := hO k hk
  have hmZ : (m : ℤ) ≤ ly.Z := by exact_mod_cast H.hmZ
  unfold Disj at *
  push_cast
  rcases h with h | h
  · left; exact h
  · right; linarith
theorem disj_win (H : Hyp ly st rm rf m) (k k' : ℕ) (hk : k + 1 ≤ k') :
    Disj ((k : ℤ) * ly.Z) (m * 1) ((k' : ℤ) * ly.Z) (m * 1) := by
  have hmZ : (m : ℤ) ≤ ly.Z := by exact_mod_cast H.hmZ
  have hk' : (k : ℤ) + 1 ≤ k' := by exact_mod_cast hk
  have hZ : (0 : ℤ) ≤ ly.Z := by positivity
  unfold Disj; left; push_cast
  nlinarith
theorem disj_win' (H : Hyp ly st rm rf m) (k k' : ℕ) (hk : k' + 1 ≤ k) :
    Disj ((k : ℤ) * ly.Z) (m * 1) ((k' : ℤ) * ly.Z) (m * 1) := by
  have h := disj_win H k' k hk
  unfold Disj at *; omega
theorem rd_good {bX : ℤ} (H : Hyp ly st rm rf m) (hO : Outside ly bX (m * m) chkRegions)
    {M : ℤ → F} (hM : Good ly.Z m st.mem M) : rd m m M bX = rd m m st.mem bX := by
  apply rd_congr
  intro x h1 h2
  apply hM
  have hmZ : (m : ℤ) ≤ ly.Z := by exact_mod_cast H.hmZ
  have e12 := hO 12 (by simp [chkRegions])
  have e13 := hO 13 (by simp [chkRegions])
  have e14 := hO 14 (by simp [chkRegions])
  have e15 := hO 15 (by simp [chkRegions])
  unfold Disj at e12 e13 e14 e15
  push_cast at e12 e13 e14 e15 h2
  unfold OutW
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
theorem good_wr (H : Hyp ly st rm rf m) {M : ℤ → F} (hM : Good ly.Z m st.mem M) (k : ℕ)
    (hk : k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) (V : Matrix (Fin m) (Fin 1) F) :
    Good ly.Z m st.mem (wr m 1 M ((k : ℤ) * ly.Z) V) := by
  intro x hx
  rw [wr_out]
  · exact hM x hx
  · unfold OutW at hx
    push_cast
    rcases hk with rfl | rfl | rfl | rfl <;> push_cast <;> omega
theorem good_self : Good (F := F) ly.Z m st.mem st.mem := fun _ _ => rfl
variable (I : InversionOracle F)
theorem tail_eval (H : Hyp ly st rm rf m) (b : Bool) (j : ℤ) (M : ℤ → F) :
    evalA I (chkTail rm rf) (SS st rf b j M) =
      PMF.pure (SS st rf (b && decide (rd m 1 M ((14 : ℕ) * ly.Z) = rd m 1 M ((15 : ℕ) * ly.Z))) j M) := by
  have hrm := H.hrm
  have hrf := H.hrf
  show (evalA I (eqB rm rOne (rB 14) (rB 15) 121) (SS st rf b j M)).bind _ = _
  rw [eqB_spec I rm rOne (rB 14) (rB 15) 121 ⟨hrm, by norm_num, by norm_num, by norm_num, by norm_num⟩
    (SS st rf b j M) m 1 ((14 : ℕ) * ly.Z) ((15 : ℕ) * ly.Z) (SS_rm H b j M) (SS_one H b j M)
    (SS_rB H b j M 14 (by norm_num)) (SS_rB H b j M 15 (by norm_num)) (SS_TZ H b j M)
    ⟨by omega, by norm_num, by norm_num, by norm_num⟩, PMF.pure_bind]
  have h121 : st.ireg 121 = 0 := (H.hT 121 (by norm_num) (by norm_num)).1
  have h120 : (SS st rf b j M).ireg rZero = 0 := by
    rw [SS_ireg H b j M rZero (by norm_num), H.hL.get rZero (by simp [constRegs, rZero])]; simp
  simp only [evalA, basicA, show (SS st rf b j M).mem = M from rfl]
  rw [Function.update_self, Function.update_of_ne (show rZero ≠ 121 by norm_num), h120]
  by_cases hE : rd m 1 M ((14 : ℕ) * ly.Z) = rd m 1 M ((15 : ℕ) * ly.Z)
  · simp only [hE, if_true]
    rw [if_neg (by norm_num), PMF.pure_bind]
    simp only [basicA]
    congr 1
    refine AS_eq rfl ?_ rfl
    funext x
    simp only [SS, Function.update_apply, decide_true, Bool.and_true]
    split_ifs <;> first | omega | (subst_vars; simp_all) | rfl
  · simp only [hE, if_false]
    rw [if_pos le_rfl, PMF.pure_bind]
    simp only [basicA]
    congr 1
    refine AS_eq rfl ?_ rfl
    funext x
    simp only [SS, Function.update_apply, decide_false, Bool.and_false]
    split_ifs <;> first | omega | (subst_vars; simp_all) | rfl
theorem step_sample (H : Hyp ly st rm rf m) (b : Bool) (j : ℤ) (M : ℤ → F) :
    evalA I (sampleB rm rOne (rB 12)) (SS st rf b j M) =
      (unifM m 1).map fun W => SS st rf b j (wr m 1 M ((12 : ℕ) * ly.Z) W) :=
  sampleB_spec I rm rOne (rB 12) ⟨H.hrm, by norm_num, by norm_num⟩ (SS st rf b j M) m 1
    ((12 : ℕ) * ly.Z) (SS_rm H b j M) (SS_one H b j M) (SS_rB H b j M 12 (by norm_num)) (SS_TZ H b j M)
theorem disj_k (H : Hyp ly st rm rf m) (k k' : ℕ) (hkk : k ≠ k') :
    Disj ((k : ℤ) * ly.Z) (m * 1) ((k' : ℤ) * ly.Z) (m * 1) := by
  rcases Nat.lt_or_gt_of_ne hkk with h | h
  · exact disj_win H k k' h
  · exact disj_win' H k k' h
theorem step_mul (H : Hyp ly st rm rf m) {sX : ℕ} (hsX : sX < 100) {bX : ℤ} (hX : st.ireg sX = bX)
    (hoX : Outside ly bX (m * m) chkRegions) (k k' : ℕ) (hk : k < 40) (hk' : k' ∈ chkRegions)
    (hkk : k ≠ k') (b : Bool) (j : ℤ) {M : ℤ → F} (hM : Good ly.Z m st.mem M) :
    evalA I (mulB rm rm rOne sX (rB k) (rB k')) (SS st rf b j M) =
      PMF.pure (SS st rf b j (wr m 1 M ((k' : ℕ) * ly.Z)
        (rd m m st.mem bX * rd m 1 M ((k : ℕ) * ly.Z)))) := by
  have hk'' : k' < 40 := by simp [chkRegions] at hk'; omega
  rw [mulB_spec I rm rm rOne sX (rB k) (rB k') ⟨H.hrm, H.hrm, by norm_num, hsX, by simp [rB]; omega,
    by simp [rB]; omega⟩ (SS st rf b j M) m m 1 bX ((k : ℕ) * ly.Z) ((k' : ℕ) * ly.Z) (SS_rm H b j M)
    (SS_rm H b j M) (SS_one H b j M) (by rw [SS_ireg_reg H b j M sX hsX, hX])
    (SS_rB H b j M k hk) (SS_rB H b j M k' hk'') (SS_TZ H b j M) (disj_out H hoX k' hk')
    (disj_k H k k' hkk)]
  show PMF.pure (SS st rf b j (wr m 1 M _ (rd m m M bX * rd m 1 M _))) = _
  rw [rd_good H hoX hM]
theorem step_copy (H : Hyp ly st rm rf m) (b : Bool) (j : ℤ) (M : ℤ → F) :
    evalA I (copyB rm rOne (rB 12) (rB 15)) (SS st rf b j M) =
      PMF.pure (SS st rf b j (wr m 1 M ((15 : ℕ) * ly.Z)
        ((1 : Matrix (Fin m) (Fin m) F) * rd m 1 M ((12 : ℕ) * ly.Z)))) := by
  rw [copyB_spec I rm rOne (rB 12) (rB 15) ⟨H.hrm, by norm_num, by norm_num, by norm_num⟩
    (SS st rf b j M) m 1 ((12 : ℕ) * ly.Z) ((15 : ℕ) * ly.Z) (SS_rm H b j M) (SS_one H b j M)
    (SS_rB H b j M 12 (by norm_num)) (SS_rB H b j M 15 (by norm_num)) (SS_TZ H b j M)
    (disj_k H 12 15 (by norm_num)), Matrix.one_mul]
  rfl
theorem step_zero (H : Hyp ly st rm rf m) (k : ℕ) (hk : k < 40) (b : Bool) (j : ℤ) (M : ℤ → F) :
    evalA I (zeroB rm rOne (rB k)) (SS st rf b j M) =
      PMF.pure (SS st rf b j (wr m 1 M ((k : ℕ) * ly.Z) 0)) :=
  zeroB_spec I rm rOne (rB k) ⟨H.hrm, by norm_num, by simp [rB]; omega⟩ (SS st rf b j M) m 1
    ((k : ℕ) * ly.Z) (SS_rm H b j M) (SS_one H b j M) (SS_rB H b j M k hk) (SS_TZ H b j M)
theorem rd_other (H : Hyp ly st rm rf m) (M : ℤ → F) (V : Matrix (Fin m) (Fin 1) F) (k k' : ℕ)
    (hkk : k ≠ k') :
    rd m 1 (wr m 1 M ((k : ℕ) * ly.Z) V) ((k' : ℕ) * ly.Z) = rd m 1 M ((k' : ℕ) * ly.Z) :=
  rd_wr_disj m 1 m 1 M _ _ V (disj_k H k' k (Ne.symm hkk))
noncomputable def chkMem (Z : ℤ) (m : ℕ) (M : ℤ → F) (B C Q : Matrix (Fin m) (Fin m) F)
    (W : Matrix (Fin m) (Fin 1) F) : ℤ → F :=
  wr m 1 (wr m 1 (wr m 1 (wr m 1 M ((12 : ℕ) * Z) W) ((13 : ℕ) * Z) (C * W)) ((14 : ℕ) * Z)
    (B * (C * W))) ((15 : ℕ) * Z) (Q * W)
theorem chkMem_good (H : Hyp ly st rm rf m) {M : ℤ → F} (hM : Good ly.Z m st.mem M)
    (B C Q : Matrix (Fin m) (Fin m) F) (W : Matrix (Fin m) (Fin 1) F) :
    Good ly.Z m st.mem (chkMem (ly.Z : ℤ) m M B C Q W) :=
  good_wr H (good_wr H (good_wr H (good_wr H hM 12 (by omega) _) 13 (by omega) _) 14 (by omega) _)
    15 (by omega) _
theorem body_eval (H : Hyp ly st rm rf m) {sB sC : ℕ} (hsB : sB < 100) (hsC : sC < 100) {bB bC : ℤ}
    (hB : st.ireg sB = bB) (hC : st.ireg sC = bC) (hoB : Outside ly bB (m * m) chkRegions)
    (hoC : Outside ly bC (m * m) chkRegions) (Q : Matrix (Fin m) (Fin m) F) (s3 : Stmt F)
    (h3 : ∀ (b : Bool) (j : ℤ) (M : ℤ → F), Good ly.Z m st.mem M → evalA I s3 (SS st rf b j M) =
      PMF.pure (SS st rf b j (wr m 1 M ((15 : ℕ) * ly.Z) (Q * rd m 1 M ((12 : ℕ) * ly.Z)))))
    (b : Bool) (j : ℤ) (M : ℤ → F) (hM : Good ly.Z m st.mem M) :
    evalA I (chkBody rm sB sC rf s3) (SS st rf b j M) =
      (unifM m 1).bind fun W => PMF.pure (SS st rf
        (b && decide (rd m m st.mem bB * (rd m m st.mem bC * W) = Q * W)) j
        (chkMem (ly.Z : ℤ) m M (rd m m st.mem bB) (rd m m st.mem bC) Q W)) := by
  simp only [chkBody, evalA]
  rw [step_sample I H, PMF.bind_map]
  congr 1
  funext W
  simp only [Function.comp_apply]
  have g1 := good_wr H hM 12 (by omega) W
  rw [step_mul I H hsC hC hoC 12 13 (by norm_num) (by simp [chkRegions]) (by norm_num) b j g1,
    PMF.pure_bind, rd_wr_same]
  have g2 := good_wr H g1 13 (by omega) (rd m m st.mem bC * W)
  rw [step_mul I H hsB hB hoB 13 14 (by norm_num) (by simp [chkRegions]) (by norm_num) b j g2,
    PMF.pure_bind, rd_wr_same]
  have g3 := good_wr H g2 14 (by omega) (rd m m st.mem bB * (rd m m st.mem bC * W))
  rw [h3 b j _ g3, PMF.pure_bind, rd_other H _ _ 14 12 (by norm_num),
    rd_other H _ _ 13 12 (by norm_num), rd_wr_same, tail_eval I H, rd_other H _ _ 15 14 (by norm_num),
    rd_wr_same, rd_wr_same]
  rfl
theorem SS_incr (b : Bool) (j : ℤ) (M : ℤ → F) :
    ({ SS st rf b j M with ireg := Function.update (SS st rf b j M).ireg 120 ((SS st rf b j M).ireg 120 + 1) } : AS F) = SS st rf b (j + 1) M := by
  refine AS_eq rfl ?_ rfl
  simp only [SS, Function.update_self, Function.update_idem]
theorem clean_mem (H : Hyp ly st rm rf m) {M : ℤ → F} (hM : Good ly.Z m st.mem M) :
    wr m 1 (wr m 1 (wr m 1 (wr m 1 M ((12 : ℕ) * ly.Z) 0) ((13 : ℕ) * ly.Z) 0) ((14 : ℕ) * ly.Z) 0)
      ((15 : ℕ) * ly.Z) 0 = st.mem := by
  have hmZ : (m : ℤ) ≤ ly.Z := by exact_mod_cast H.hmZ
  have r12 := H.hR 12 (by simp [chkRegions])
  have r13 := H.hR 13 (by simp [chkRegions])
  have r14 := H.hR 14 (by simp [chkRegions])
  have r15 := H.hR 15 (by simp [chkRegions])
  unfold RZ at r12 r13 r14 r15
  push_cast at r12 r13 r14 r15
  funext x
  simp only [wr_col_zero]
  push_cast
  split_ifs with h1 h2 h3 h4
  · exact (r15 x h1.1 (by linarith [h1.2])).symm
  · exact (r14 x h2.1 (by linarith [h2.2])).symm
  · exact (r13 x h3.1 (by linarith [h3.2])).symm
  · exact (r12 x h4.1 (by linarith [h4.2])).symm
  · apply hM
    unfold OutW
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
theorem clean_eval (H : Hyp ly st rm rf m) (b : Bool) (j : ℤ) {M : ℤ → F}
    (hM : Good ly.Z m st.mem M) :
    evalA I (chkClean rm) (SS st rf b j M) = PMF.pure (TT st rf b) := by
  simp only [chkClean, evalA]
  rw [step_zero I H 12 (by norm_num), PMF.pure_bind, step_zero I H 13 (by norm_num), PMF.pure_bind,
    step_zero I H 14 (by norm_num), PMF.pure_bind, step_zero I H 15 (by norm_num), PMF.pure_bind]
  simp only [basicA]
  congr 1
  have h120 : st.ireg 120 = 0 := (H.hT 120 (by norm_num) (by norm_num)).1
  have hrf := H.hrf
  refine AS_eq rfl ?_ (clean_mem H hM)
  funext x
  simp only [SS, TT, Function.update_apply]
  split_ifs <;> first | omega | (subst_vars; simp_all) | rfl
theorem loop_eval (H : Hyp ly st rm rf m) {sB sC : ℕ} (hsB : sB < 100) (hsC : sC < 100) {bB bC : ℤ}
    (hB : st.ireg sB = bB) (hC : st.ireg sC = bC) (hoB : Outside ly bB (m * m) chkRegions)
    (hoC : Outside ly bC (m * m) chkRegions) (Q : Matrix (Fin m) (Fin m) F) (s3 : Stmt F)
    (h3 : ∀ (b : Bool) (j : ℤ) (M : ℤ → F), Good ly.Z m st.mem M → evalA I s3 (SS st rf b j M) =
      PMF.pure (SS st rf b j (wr m 1 M ((15 : ℕ) * ly.Z) (Q * rd m 1 M ((12 : ℕ) * ly.Z))))) :
    ∀ (k : ℕ) (b : Bool) (j : ℤ) (M : ℤ → F), Good ly.Z m st.mem M →
    (loopA (evalA I (chkBody rm sB sC rf s3)) 120 k (SS st rf b j M)).bind (evalA I (chkClean rm)) =
      (freivM (rd m m st.mem bB) (rd m m st.mem bC) Q k).map fun c => TT st rf (b && c) := by
  intro k
  induction k with
  | zero =>
    intro b j M hM
    simp only [loopA, freivM, PMF.pure_bind, PMF.pure_map, Bool.and_true]
    exact clean_eval I H b j hM
  | succ k ih =>
    intro b j M hM
    simp only [loopA, freivM]
    rw [body_eval I H hsB hsC hB hC hoB hoC Q s3 h3 b j M hM, PMF.bind_bind, PMF.bind_bind,
      PMF.map_bind]
    congr 1
    funext W
    rw [PMF.pure_bind, SS_incr, ih _ _ _ (chkMem_good H hM (rd m m st.mem bB) (rd m m st.mem bC) Q W), PMF.map_comp]
    congr 1
    funext c
    simp only [Function.comp_apply, Bool.and_assoc]
end core
end ZamirInversion581.Mult.ZI
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem mZ_le (ly : Lay) (m : ℕ) (hm2 : m ≤ 2 * ly.n) : m ≤ ly.Z := by
  unfold Lay.Z
  have : 2 * ly.n + ly.r ≤ (2 * ly.n + ly.r) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega
theorem checkG_spec (I : InversionOracle F) (ly : Lay) (rm rcnt sB sC rf : ℕ)
    (hp : rm < 100 ∧ rcnt < 100 ∧ sB < 100 ∧ sC < 100) (hrf : 125 ≤ rf ∧ rf < 150)
    (st : AS F) (m k : ℕ) (bB bC : ℤ) (hL : LayOK ly st) (hT : TZ 100 125 st)
    (hR : ∀ g ∈ chkRegions, RZ ly g st) (hm : st.ireg rm = m) (hm2 : m ≤ 2 * ly.n)
    (hk : st.ireg rcnt = k) (hB : st.ireg sB = bB) (hC : st.ireg sC = bC)
    (hoB : Outside ly bB (m * m) chkRegions) (hoC : Outside ly bC (m * m) chkRegions)
    (Q : Matrix (Fin m) (Fin m) F) (s3 : Stmt F)
    (h3 : Hyp ly st rm rf m → ∀ (b : Bool) (j : ℤ) (M : ℤ → F), Good ly.Z m st.mem M →
      evalA I s3 (SS st rf b j M) =
      PMF.pure (SS st rf b j (wr m 1 M ((15 : ℕ) * ly.Z) (Q * rd m 1 M ((12 : ℕ) * ly.Z))))) :
    evalA I (checkG rm rcnt sB sC rf s3) st =
      (freiv (rd m m st.mem bB) (rd m m st.mem bC) Q k).map fun b =>
        { st with ireg := (Function.update st.ireg rf (if b then 1 else 0)) } := by
  have H : Hyp ly st rm rf m := ⟨hL, hT, hR, hp.1, hrf.1, hm, mZ_le ly m hm2⟩
  have L := loop_eval I H hp.2.2.1 hp.2.2.2 hB hC hoB hoC Q s3 (h3 H) k true 0 st.mem good_self
  have e : (fun c => TT st rf (true && c)) =
      fun b => { st with ireg := (Function.update st.ireg rf (if b then 1 else 0)) } := by
    funext c; simp only [TT, Bool.true_and]
  rw [e, freivM_eq] at L
  rw [← L]
  simp only [checkG, evalA, basicA, PMF.pure_bind]
  have hrcnt : (Function.update (Function.update st.ireg rf 0) rf
      (Function.update st.ireg rf 0 rf + 1)) rcnt = k := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hk]
  simp only [hrcnt, Int.toNat_natCast]
  congr 2
  refine AS_eq rfl ?_ rfl
  funext x
  simp only [SS, Function.update_apply]
  split_ifs <;> simp_all
theorem body_wI (rm sB sC rf : ℕ) (s3 : Stmt F) (hs3 : s3.wI ⊆ Finset.Ico 100 120) :
    (chkBody rm sB sC rf s3).wI ⊆ insert rf (insert 121 (Finset.Ico 100 120)) := by
  have hsub : ∀ {A : Finset ℕ}, A ⊆ Finset.Ico 100 120 →
      A ⊆ insert rf (insert 121 (Finset.Ico 100 120)) := fun h =>
    h.trans (by intro x hx; simp only [Finset.mem_insert]; exact Or.inr (Or.inr hx))
  simp only [chkBody, chkTail, Stmt.wI, insWI]
  refine Finset.union_subset (hsub (sampleB_wI _ _ _)) (Finset.union_subset (hsub (mulB_wI _ _ _ _ _ _))
    (Finset.union_subset (hsub (mulB_wI _ _ _ _ _ _)) (Finset.union_subset (hsub hs3)
    (Finset.union_subset ((eqB_wI _ _ _ _ _).trans ?_) (Finset.union_subset ?_ ?_)))))
  · intro x hx; simp only [Finset.mem_insert] at hx ⊢; tauto
  · intro x hx; simp at hx ⊢; tauto
  · intro x hx; simp at hx ⊢; tauto
set_option maxHeartbeats 2000000 in
theorem checkG_wI (rm rcnt sB sC rf : ℕ) (s3 : Stmt F) (hs3 : s3.wI ⊆ Finset.Ico 100 120) :
    (checkG rm rcnt sB sC rf s3).wI ⊆ insert rf (Finset.Ico 100 125) := by
  have hb := body_wI rm sB sC rf s3 hs3
  intro x hx
  simp only [checkG, chkClean, Stmt.wI, insWI, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hx
  simp only [Finset.mem_insert, Finset.mem_Ico]
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | omega
    | (have := hb h; simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega)
    | (have := zeroB_wI (F := F) _ _ _ h; simp only [Finset.mem_Ico] at this; omega)
    | (rcases h with h | h <;> [omega; (have := hb h; simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega)])
theorem checkG_wf (rm rcnt sB sC rf : ℕ) (hp : rm < 100 ∧ rcnt < 100 ∧ sB < 100 ∧ sC < 100)
    (hrf : 125 ≤ rf ∧ rf < 150) (s3 : Stmt F) (hs3 : s3.wI ⊆ Finset.Ico 100 120) (hw3 : s3.WF) :
    (checkG rm rcnt sB sC rf s3).WF := by
  have hb := body_wI rm sB sC rf s3 hs3
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨rfl, rfl, ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · intro h; have := hb h; simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
  · intro h; have := hb h; simp only [Finset.mem_insert, Finset.mem_Ico] at this; omega
  · refine ⟨sampleB_wf _ _ _ ⟨h1, by norm_num, by norm_num⟩,
      mulB_wf _ _ _ _ _ _ ⟨h1, h1, by norm_num, h4, by norm_num, by norm_num⟩,
      mulB_wf _ _ _ _ _ _ ⟨h1, h1, by norm_num, h3, by norm_num, by norm_num⟩, hw3,
      eqB_wf _ _ _ _ _ ⟨h1, by norm_num, by norm_num, by norm_num, Or.inr (by norm_num)⟩,
      ⟨rfl, trivial⟩, rfl⟩
  · refine ⟨zeroB_wf _ _ _ ⟨h1, by norm_num, by norm_num⟩, zeroB_wf _ _ _ ⟨h1, by norm_num, by norm_num⟩,
      zeroB_wf _ _ _ ⟨h1, by norm_num, by norm_num⟩, zeroB_wf _ _ _ ⟨h1, by norm_num, by norm_num⟩, rfl⟩
theorem constRegs_lt : ∀ x ∈ constRegs, x < 100 := by
  intro x hx; simp [constRegs] at hx; omega
theorem checkG_okC (rm rcnt sB sC rf : ℕ) (hm : rm ∈ constRegs) (hk : rcnt ∈ constRegs)
    (hrf : 125 ≤ rf ∧ rf < 150) (s3 : Stmt F) (hs3 : s3.OkC constRegs) :
    (checkG rm rcnt sB sC rf s3).OkC constRegs := by
  have hOne : rOne ∈ constRegs := by simp [constRegs, rOne]
  have hrfC : rf ∉ constRegs := fun h => by have := constRegs_lt rf h; omega
  have h120 : (120 : ℕ) ∉ constRegs := fun h => by have := constRegs_lt 120 h; omega
  have h121 : (121 : ℕ) ∉ constRegs := fun h => by have := constRegs_lt 121 h; omega
  unfold checkG chkBody chkClean chkTail
  simp only [Stmt.OkC]
  constructorm* _ ∧ _
  all_goals first
    | exact hk | exact h120 | exact hs3 | trivial
    | exact sampleB_okC _ _ _ constRegs constRegs_lt hm hOne
    | exact mulB_okC _ _ _ _ _ _ constRegs constRegs_lt hm hm hOne
    | exact zeroB_okC _ _ _ constRegs constRegs_lt hm hOne
    | exact eqB_okC _ _ _ _ _ constRegs constRegs_lt hm hOne h121
    | (intro r a c h; cases h)
    | (intro r hr; simp only [insWI, Finset.mem_singleton] at hr; subst hr; assumption)
theorem checkG_tub (ly : Lay) (rm rcnt sB sC rf : ℕ) (T : ℕ → ℝ) (s3 : Stmt F)
    (hs3 : s3.tub T ly.env ≤ 60 * ((ly.env rm : ℝ) + 1) ^ 2) :
    (checkG rm rcnt sB sC rf s3).tub T ly.env ≤
      1000 * ((ly.env rcnt : ℝ) + 1) * ((ly.env rm : ℝ) + 1) ^ 2 := by
  set a : ℝ := (ly.env rm : ℝ)
  set K : ℝ := (ly.env rcnt : ℝ)
  have ha : 0 ≤ a := by positivity
  have hK : 0 ≤ K := by positivity
  have h1 : ((ly.env rOne : ℕ) : ℝ) = 1 := by simp
  have hs := sampleB_tub (F := F) rm rOne (rB 12) T ly.env
  have hm1 := mulB_tub (F := F) rm rm rOne sC (rB 12) (rB 13) T ly.env
  have hm2 := mulB_tub (F := F) rm rm rOne sB (rB 13) (rB 14) T ly.env
  have he := eqB_tub (F := F) rm rOne (rB 14) (rB 15) 121 T ly.env
  have hz2 := zeroB_tub (F := F) rm rOne (rB 12) T ly.env
  have hz3 := zeroB_tub (F := F) rm rOne (rB 13) T ly.env
  have hz4 := zeroB_tub (F := F) rm rOne (rB 14) T ly.env
  have hz5 := zeroB_tub (F := F) rm rOne (rB 15) T ly.env
  rw [h1] at hs hm1 hm2 he hz2 hz3 hz4 hz5
  have hb : (chkBody rm sB sC rf s3).tub T ly.env ≤ 264 * (a + 1) ^ 2 := by
    simp only [chkBody, chkTail, Stmt.tub]
    norm_num
    nlinarith
  have hc : (chkClean (F := F) rm).tub T ly.env ≤ 161 * (a + 1) ^ 2 := by
    simp only [chkClean, Stmt.tub]
    nlinarith
  simp only [checkG, Stmt.tub]
  have : K * ((chkBody rm sB sC rf s3).tub T ly.env + 3) ≤ K * (267 * (a + 1) ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ hK; nlinarith
  nlinarith
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def checkB (rm rcnt sB sC sQ rf : ℕ) : Stmt F :=
  checkG rm rcnt sB sC rf (mulB rm rm rOne sQ (rB 12) (rB 15))
noncomputable def checkIdB (rm rcnt sB sC rf : ℕ) : Stmt F :=
  checkG rm rcnt sB sC rf (copyB rm rOne (rB 12) (rB 15))
theorem checkB_spec (I : InversionOracle F) (ly : Lay) (rm rcnt sB sC sQ rf : ℕ)
    (hp : rm < 100 ∧ rcnt < 100 ∧ sB < 100 ∧ sC < 100 ∧ sQ < 100) (hrf : 125 ≤ rf ∧ rf < 150)
    (st : AS F) (m k : ℕ) (bB bC bQ : ℤ) (hL : LayOK ly st) (hT : TZ 100 125 st)
    (hR : ∀ g ∈ chkRegions, RZ ly g st) (hm : st.ireg rm = m) (hm2 : m ≤ 2 * ly.n)
    (hk : st.ireg rcnt = k) (hB : st.ireg sB = bB) (hC : st.ireg sC = bC) (hQ : st.ireg sQ = bQ)
    (hoB : Outside ly bB (m * m) chkRegions) (hoC : Outside ly bC (m * m) chkRegions)
    (hoQ : Outside ly bQ (m * m) chkRegions) :
    evalA I (checkB rm rcnt sB sC sQ rf) st =
      (freiv (rd m m st.mem bB) (rd m m st.mem bC) (rd m m st.mem bQ) k).map fun b =>
        { st with ireg := (Function.update st.ireg rf (if b then 1 else 0)) } := by
  exact checkG_spec I ly rm rcnt sB sC rf ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩ hrf st m k bB bC hL hT hR
    hm hm2 hk hB hC hoB hoC (rd m m st.mem bQ) _ (fun H b j M hM =>
      step_mul I H hp.2.2.2.2 hQ hoQ 12 15 (by norm_num) (by simp [chkRegions]) (by norm_num) b j hM)
theorem checkIdB_spec (I : InversionOracle F) (ly : Lay) (rm rcnt sB sC rf : ℕ)
    (hp : rm < 100 ∧ rcnt < 100 ∧ sB < 100 ∧ sC < 100) (hrf : 125 ≤ rf ∧ rf < 150)
    (st : AS F) (m k : ℕ) (bB bC : ℤ) (hL : LayOK ly st) (hT : TZ 100 125 st)
    (hR : ∀ g ∈ chkRegions, RZ ly g st) (hm : st.ireg rm = m) (hm2 : m ≤ 2 * ly.n)
    (hk : st.ireg rcnt = k) (hB : st.ireg sB = bB) (hC : st.ireg sC = bC)
    (hoB : Outside ly bB (m * m) chkRegions) (hoC : Outside ly bC (m * m) chkRegions) :
    evalA I (checkIdB rm rcnt sB sC rf) st =
      (freivId (rd m m st.mem bB) (rd m m st.mem bC) k).map fun b =>
        { st with ireg := (Function.update st.ireg rf (if b then 1 else 0)) } := by
  rw [freivId_eq]
  exact checkG_spec I ly rm rcnt sB sC rf hp hrf st m k bB bC hL hT hR
    hm hm2 hk hB hC hoB hoC 1 _ (fun H b j M _ => step_copy I H b j M)
theorem checkB_wf (rm rcnt sB sC sQ rf : ℕ) (hp : rm < 100 ∧ rcnt < 100 ∧ sB < 100 ∧ sC < 100 ∧ sQ < 100)
    (hrf : 125 ≤ rf ∧ rf < 150) : (checkB (F := F) rm rcnt sB sC sQ rf).WF :=
  checkG_wf rm rcnt sB sC rf ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩ hrf _ (mulB_wI _ _ _ _ _ _)
    (mulB_wf _ _ _ _ _ _ ⟨hp.1, hp.1, by norm_num, hp.2.2.2.2, by norm_num, by norm_num⟩)
theorem checkIdB_wf (rm rcnt sB sC rf : ℕ) (hp : rm < 100 ∧ rcnt < 100 ∧ sB < 100 ∧ sC < 100)
    (hrf : 125 ≤ rf ∧ rf < 150) : (checkIdB (F := F) rm rcnt sB sC rf).WF :=
  checkG_wf rm rcnt sB sC rf hp hrf _ (copyB_wI _ _ _ _)
    (copyB_wf _ _ _ _ ⟨hp.1, by norm_num, by norm_num, by norm_num⟩)
theorem checkB_wI (rm rcnt sB sC sQ rf : ℕ) :
    (checkB (F := F) rm rcnt sB sC sQ rf).wI ⊆ insert rf (Finset.Ico 100 125) :=
  checkG_wI rm rcnt sB sC rf _ (mulB_wI _ _ _ _ _ _)
theorem checkIdB_wI (rm rcnt sB sC rf : ℕ) :
    (checkIdB (F := F) rm rcnt sB sC rf).wI ⊆ insert rf (Finset.Ico 100 125) :=
  checkG_wI rm rcnt sB sC rf _ (copyB_wI _ _ _ _)
theorem checkB_okC (rm rcnt sB sC sQ rf : ℕ) (hm : rm ∈ constRegs) (hk : rcnt ∈ constRegs)
    (hrf : 125 ≤ rf ∧ rf < 150) : (checkB (F := F) rm rcnt sB sC sQ rf).OkC constRegs :=
  checkG_okC rm rcnt sB sC rf hm hk hrf _
    (mulB_okC _ _ _ _ _ _ constRegs constRegs_lt hm hm (by simp [constRegs, rOne]))
theorem checkIdB_okC (rm rcnt sB sC rf : ℕ) (hm : rm ∈ constRegs) (hk : rcnt ∈ constRegs)
    (hrf : 125 ≤ rf ∧ rf < 150) : (checkIdB (F := F) rm rcnt sB sC rf).OkC constRegs :=
  checkG_okC rm rcnt sB sC rf hm hk hrf _
    (copyB_okC _ _ _ _ constRegs constRegs_lt hm (by simp [constRegs, rOne]))
theorem checkB_tub (ly : Lay) (rm rcnt sB sC sQ rf : ℕ) (T : ℕ → ℝ) (hm : rm ∈ constRegs) (hk : rcnt ∈ constRegs) :
    (checkB (F := F) rm rcnt sB sC sQ rf).tub T ly.env ≤
      1000 * ((ly.env rcnt : ℝ) + 1) * ((ly.env rm : ℝ) + 1) ^ 2 := by
  apply checkG_tub
  have h := mulB_tub (F := F) rm rm rOne sQ (rB 12) (rB 15) T ly.env
  rw [env_rOne] at h
  push_cast at h
  nlinarith [h]
theorem checkIdB_tub (ly : Lay) (rm rcnt sB sC rf : ℕ) (T : ℕ → ℝ) (hm : rm ∈ constRegs) (hk : rcnt ∈ constRegs) :
    (checkIdB (F := F) rm rcnt sB sC rf).tub T ly.env ≤
      1000 * ((ly.env rcnt : ℝ) + 1) * ((ly.env rm : ℝ) + 1) ^ 2 := by
  apply checkG_tub
  have h := copyB_tub (F := F) rm rOne (rB 12) (rB 15) T ly.env
  rw [env_rOne] at h
  push_cast at h
  have ha : (0 : ℝ) ≤ ly.env rm := by positivity
  nlinarith [h]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FGJ
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI
variable {F : Type*}
theorem wr_apply_out (a b : ℕ) (m : ℤ → F) (B : ℤ) (M : Matrix (Fin a) (Fin b) F) (x : ℤ)
    (hx : ¬ ∃ p : Fin a × Fin b, B + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x) : wr a b m B M x = m x := by
  classical
  unfold wr; rw [dif_neg hx]
theorem wr_addr' (a b : ℕ) (m : ℤ → F) (B : ℤ) (M : Matrix (Fin a) (Fin b) F) (i j : ℕ)
    (hi : i < a) (hj : j < b) : wr a b m B M (B + (b : ℤ) * (i : ℤ) + (j : ℤ)) = M ⟨i, hi⟩ ⟨j, hj⟩ :=
  wr_addr a b m B M ⟨i, hi⟩ ⟨j, hj⟩
theorem wr_rd_self' (a b : ℕ) (m : ℤ → F) (B : ℤ) : wr a b m B (rd a b m B) = m := by
  funext x
  by_cases hx : ∃ p : Fin a × Fin b, B + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x
  · obtain ⟨p, rfl⟩ := hx
    rw [wr_addr]; rfl
  · exact wr_apply_out a b m B _ x hx
theorem wr_wr' (a b : ℕ) (m : ℤ → F) (B : ℤ) (M N : Matrix (Fin a) (Fin b) F) :
    wr a b (wr a b m B M) B N = wr a b m B N := by
  funext x
  by_cases hx : ∃ p : Fin a × Fin b, B + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x
  · obtain ⟨p, rfl⟩ := hx
    rw [wr_addr, wr_addr]
  · rw [wr_apply_out a b _ B _ x hx, wr_apply_out a b _ B _ x hx, wr_apply_out a b _ B _ x hx]
theorem wr_comm' (a b a' b' : ℕ) (m : ℤ → F) (B B' : ℤ) (M : Matrix (Fin a) (Fin b) F)
    (M' : Matrix (Fin a') (Fin b') F) (h : Disj B (a * b) B' (a' * b')) :
    wr a b (wr a' b' m B' M') B M = wr a' b' (wr a b m B M) B' M' := by
  funext x
  simp only [Disj] at h
  push_cast at h
  by_cases hx : ∃ p : Fin a × Fin b, B + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x
  · obtain ⟨p, rfl⟩ := hx
    rw [wr_addr]
    have hr := addr_range B p.1 p.2
    rw [wr_apply_out a' b' _ B' _ _ ?_, wr_addr]
    rintro ⟨q, hq⟩
    have := addr_range B' q.1 q.2
    rw [hq] at this
    rcases h with h | h <;> nlinarith
  · rw [wr_apply_out a b _ B _ x hx]
    by_cases hx' : ∃ p : Fin a' × Fin b', B' + (b' : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x
    · obtain ⟨p, rfl⟩ := hx'
      rw [wr_addr, wr_addr]
    · rw [wr_apply_out a' b' _ B' _ x hx', wr_apply_out a' b' _ B' _ x hx', wr_apply_out a b _ B _ x hx]
theorem wr_update' (a b : ℕ) (m : ℤ → F) (B : ℤ) (M : Matrix (Fin a) (Fin b) F) (i j : ℕ)
    (hi : i < a) (hj : j < b) (v : F) :
    Function.update (wr a b m B M) (B + (b : ℤ) * (i : ℤ) + (j : ℤ)) v =
      wr a b m B (Matrix.of fun p q => if (p : ℕ) = i ∧ (q : ℕ) = j then v else M p q) := by
  funext x
  by_cases hx : ∃ p : Fin a × Fin b, B + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = x
  · obtain ⟨p, rfl⟩ := hx
    rw [wr_addr, Matrix.of_apply]
    by_cases hp : (p.1 : ℕ) = i ∧ (p.2 : ℕ) = j
    · rw [if_pos hp]
      have : B + (b : ℤ) * (p.1 : ℤ) + (p.2 : ℤ) = B + (b : ℤ) * (i : ℤ) + (j : ℤ) := by
        rw [hp.1.symm, hp.2.symm]
      rw [this, Function.update_self]
    · rw [if_neg hp, Function.update_of_ne, wr_addr]
      intro e
      have := addr_inj B p (⟨i, hi⟩, ⟨j, hj⟩) e
      apply hp; rw [this]; exact ⟨rfl, rfl⟩
  · rw [wr_apply_out a b _ B _ x hx, Function.update_of_ne, wr_apply_out a b _ B _ x hx]
    intro e; exact hx ⟨(⟨i, hi⟩, ⟨j, hj⟩), e.symm⟩
theorem wr_zero_self [Zero F] (a b : ℕ) (m : ℤ → F) (B : ℤ)
    (h : ∀ x, B ≤ x → x < B + (a : ℤ) * b → m x = 0) : wr a b m B 0 = m := by
  have : rd a b m B = 0 := by
    funext i j
    have := addr_range B i j
    exact h _ this.1 this.2
  rw [← this, wr_rd_self']
theorem rd_zero_of [Zero F] (a b : ℕ) (m : ℤ → F) (B : ℤ)
    (h : ∀ x, B ≤ x → x < B + (a : ℤ) * b → m x = 0) : rd a b m B = 0 := by
  funext i j
  have := addr_range B i j
  exact h _ this.1 this.2
theorem disj_symm (x : ℤ) (lx : ℕ) (y : ℤ) (ly : ℕ) (h : Disj x lx y ly) : Disj y ly x lx := by
  unfold Disj at *; tauto
theorem as_eq {a b : AS F} (h1 : a.reg = b.reg) (h2 : a.ireg = b.ireg) (h3 : a.mem = b.mem) : a = b := by
  cases a; cases b; simp_all
variable [Field F] [Fintype F] [DecidableEq F]
theorem evalA_seq (I : InversionOracle F) (s t : Stmt F) (a : AS F) :
    evalA I (.seq s t) a = (evalA I s a).bind (evalA I t) := rfl
theorem evalA_ins (I : InversionOracle F) (i : Instr F) (a : AS F) :
    evalA I (.ins i) a = basicA I i a := rfl
theorem evalA_ifEq (I : InversionOracle F) (x y : ℕ) (s t : Stmt F) (a : AS F) :
    evalA I (.ifEq x y s t) a = if a.reg x = a.reg y then evalA I s a else evalA I t a := rfl
theorem evalA_ifLe (I : InversionOracle F) (x y : ℕ) (s t : Stmt F) (a : AS F) :
    evalA I (.ifLe x y s t) a = if a.ireg x ≤ a.ireg y then evalA I s a else evalA I t a := rfl
theorem evalA_skip (I : InversionOracle F) (a : AS F) : evalA I .skip a = PMF.pure a := rfl
theorem evalA_forUp (I : InversionOracle F) (i lim : ℕ) (body : Stmt F) (a : AS F) :
    evalA I (.forUp i lim body) a =
      loopA (evalA I body) i (a.ireg lim).toNat { a with ireg := Function.update a.ireg i 0 } := rfl
theorem loopA_chain (f : AS F → PMF (AS F)) (c : ℕ) (S T : ℕ → AS F) (n : ℕ)
    (hf : ∀ k < n, f (S k) = PMF.pure (T k))
    (hb : ∀ k < n, { T k with ireg := Function.update (T k).ireg c ((T k).ireg c + 1) } = S (k + 1)) :
    loopA f c n (S 0) = PMF.pure (S n) := by
  suffices h : ∀ m ≤ n, loopA f c m (S (n - m)) = PMF.pure (S n) by
    have := h n le_rfl; rwa [Nat.sub_self] at this
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [loopA, hf _ (by omega), PMF.pure_bind, hb _ (by omega),
      show n - (m + 1) + 1 = n - m by omega]
    exact ih (by omega)
end ZamirInversion581.Mult.ZI.FGJ
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FGJ
open Matrix
variable {F : Type*} [Field F] [DecidableEq F] {r : ℕ}
def addRow (M : Matrix (Fin r) (Fin r) F) (i j : Fin r) (c : F) : Matrix (Fin r) (Fin r) F :=
  M.updateRow i (M i + c • M j)
def scaleRow (M : Matrix (Fin r) (Fin r) F) (i : Fin r) (c : F) : Matrix (Fin r) (Fin r) F :=
  M.updateRow i (c • M i)
def iterF {α : Type*} (f : Fin r → α → α) : ℕ → α → α
  | 0, a => a
  | n + 1, a => if h : n < r then f ⟨n, h⟩ (iterF f n a) else iterF f n a
theorem iterF_succ_lt {α : Type*} (f : Fin r → α → α) (n : ℕ) (h : n < r) (a : α) :
    iterF f (n + 1) a = f ⟨n, h⟩ (iterF f n a) := by
  simp [iterF, h]
abbrev MM (F : Type*) (r : ℕ) := Matrix (Fin r) (Fin r) F × Matrix (Fin r) (Fin r) F
def stA (j p : Fin r) (x : MM F r) : MM F r :=
  if j < p ∧ x.1 j j = 0 then (addRow x.1 j p 1, addRow x.2 j p 1) else x
def phA (j : Fin r) (x : MM F r) : MM F r := iterF (stA j) r x
def phB (j : Fin r) (x : MM F r) : MM F r :=
  (scaleRow x.1 j (x.1 j j)⁻¹, scaleRow x.2 j (x.1 j j)⁻¹)
def stC (j i : Fin r) (x : MM F r) : MM F r :=
  if i = j then x else (addRow x.1 i j (0 - x.1 i j), addRow x.2 i j (0 - x.1 i j))
def phC (j : Fin r) (x : MM F r) : MM F r := iterF (stC j) r x
def colStep (j : Fin r) (t : MM F r × Bool) : MM F r × Bool :=
  (phC j (phB j (phA j t.1)), t.2 && decide ((phA j t.1).1 j j ≠ 0))
def gjPure (W : Matrix (Fin r) (Fin r) F) : MM F r × Bool := iterF colStep r ((W, 1), true)
noncomputable def gjOut (W : Matrix (Fin r) (Fin r) F) : Matrix (Fin r) (Fin r) F :=
  if (gjPure W).2 = true then (gjPure W).1.2 else 0
theorem addRow_mul (R W : Matrix (Fin r) (Fin r) F) (i j : Fin r) (c : F) :
    addRow R i j c * W = addRow (R * W) i j c := by
  ext a b
  simp only [addRow, updateRow_apply, mul_apply]
  split_ifs
  · simp [mul_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  · rfl
theorem scaleRow_mul (R W : Matrix (Fin r) (Fin r) F) (i : Fin r) (c : F) :
    scaleRow R i c * W = scaleRow (R * W) i c := by
  ext a b
  simp only [scaleRow, updateRow_apply, mul_apply]
  split_ifs
  · simp [mul_apply, Finset.mul_sum, mul_assoc]
  · rfl
theorem det_addRow (R : Matrix (Fin r) (Fin r) F) (i j : Fin r) (h : i ≠ j) (c : F) :
    (addRow R i j c).det = R.det := det_updateRow_add_smul_self R h c
theorem det_scaleRow (R : Matrix (Fin r) (Fin r) F) (i : Fin r) (c : F) :
    (scaleRow R i c).det = c * R.det := by
  rw [scaleRow, det_updateRow_smul, updateRow_eq_self]
theorem addRow_apply (M : Matrix (Fin r) (Fin r) F) (i j : Fin r) (c : F) (a b : Fin r) :
    addRow M i j c a b = if a = i then M i b + c * M j b else M a b := by
  simp [addRow, updateRow_apply]
theorem scaleRow_apply (M : Matrix (Fin r) (Fin r) F) (i : Fin r) (c : F) (a b : Fin r) :
    scaleRow M i c a b = if a = i then c * M i b else M a b := by
  simp [scaleRow, updateRow_apply]
def UnitCols (L : Matrix (Fin r) (Fin r) F) (j : ℕ) : Prop :=
  ∀ c : Fin r, (c : ℕ) < j → ∀ i : Fin r, L i c = if i = c then 1 else 0
theorem phA_inv (W : Matrix (Fin r) (Fin r) F) (j : Fin r) (L R : Matrix (Fin r) (Fin r) F)
    (hLR : L = R * W) (n : ℕ) :
    let y := iterF (stA j) n (L, R)
    y.1 = y.2 * W ∧ y.2.det = R.det ∧ (∀ i : Fin r, i ≠ j → y.1 i = L i) ∧
      (UnitCols L j → UnitCols y.1 j) ∧
      (y.1 j j = 0 → L j j = 0 ∧ ∀ p : Fin r, j < p → (p : ℕ) < n → L p j = 0) := by
  induction n with
  | zero =>
    refine ⟨hLR, rfl, fun _ _ => rfl, id, fun h => ⟨h, fun p _ hp => absurd hp (Nat.not_lt_zero _)⟩⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    by_cases hn : n < r
    · simp only [iterF_succ_lt _ n hn]
      set y := iterF (stA j) n (L, R) with hy
      unfold stA
      by_cases hc : j < (⟨n, hn⟩ : Fin r) ∧ y.1 j j = 0
      · rw [if_pos hc]
        have hjn : (⟨n, hn⟩ : Fin r) ≠ j := fun e => by rw [e] at hc; exact lt_irrefl _ hc.1
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only; rw [addRow_mul, ← h1]
        · simp only; rw [det_addRow _ _ _ (Ne.symm hjn), h2]
        · intro i hi; simp only; ext b; rw [addRow_apply, if_neg hi, h3 i hi]
        · intro hU c hcj i
          have hnc : (⟨n, hn⟩ : Fin r) ≠ c := by
            intro e; rw [← e] at hcj; have := hc.1; simp [Fin.lt_def] at this; omega
          have hjc : j ≠ c := fun e => by rw [e] at hcj; exact lt_irrefl _ hcj
          simp only; rw [addRow_apply]
          by_cases hij : i = j
          · rw [if_pos hij, h4 hU c hcj j, h4 hU c hcj ⟨n, hn⟩, if_neg hnc, if_neg hjc, hij, if_neg hjc]
            ring
          · rw [if_neg hij]; exact h4 hU c hcj i
        · intro hz
          simp only at hz
          rw [addRow_apply, if_pos rfl, hc.2, zero_add, one_mul, h3 _ hjn] at hz
          refine ⟨(h5 hc.2).1, fun p hp hpn => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hpn with h | h
          · exact (h5 hc.2).2 p hp h
          · have : p = ⟨n, hn⟩ := Fin.ext h
            rw [this]; exact hz
      · rw [if_neg hc]
        refine ⟨h1, h2, h3, h4, fun hz => ⟨(h5 hz).1, fun p hp hpn => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hpn with h | h
        · exact (h5 hz).2 p hp h
        · exfalso; apply hc
          have : p = ⟨n, hn⟩ := Fin.ext h
          exact ⟨this ▸ hp, hz⟩
    · simp only [iterF, hn, dite_false]
      refine ⟨h1, h2, h3, h4, fun hz => ⟨(h5 hz).1, fun p hp hpn => (h5 hz).2 p hp (by omega)⟩⟩
theorem det_zero_of_col (L : Matrix (Fin r) (Fin r) F) (j : Fin r) (hU : UnitCols L j)
    (hz : ∀ i : Fin r, j ≤ i → L i j = 0) : L.det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  refine ⟨fun k => if k = j then 1 else if k < j then -(L k j) else 0, ?_, ?_⟩
  · intro h
    have := congrFun h j
    simp at this
  · funext i
    simp only [mulVec, dotProduct, Pi.zero_apply]
    have hpt : ∀ k : Fin r, L i k * (if k = j then 1 else if k < j then -(L k j) else 0) =
        (if k = j then L i j else 0) + (if k = i then (if i < j then -(L i j) else 0) else 0) := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
      · by_cases hk : k < j
        · rw [if_neg hkj, if_pos hk, hU k hk i, if_neg hkj]
          by_cases hki : k = i
          · subst hki; simp [hk]
          · rw [if_neg (Ne.symm hki), if_neg hki]; simp
        · rw [if_neg hkj, if_neg hk, if_neg hkj, mul_zero, zero_add]
          by_cases hki : k = i
          · subst hki; rw [if_pos rfl, if_neg hk]
          · rw [if_neg hki]
    rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    by_cases hij : i < j
    · rw [if_pos hij]; ring
    · rw [if_neg hij, hz i (not_lt.1 hij)]; ring
theorem phC_inv (W : Matrix (Fin r) (Fin r) F) (j : Fin r) (L R : Matrix (Fin r) (Fin r) F)
    (hLR : L = R * W) (n : ℕ) :
    let y := iterF (stC j) n (L, R)
    y.1 = y.2 * W ∧ y.2.det = R.det ∧ y.1 j = L j ∧
      (L j j = 1 → UnitCols L j → UnitCols y.1 j ∧ ∀ i : Fin r, i ≠ j → (i : ℕ) < n → y.1 i j = 0) := by
  induction n with
  | zero =>
    exact ⟨hLR, rfl, rfl, fun _ hU => ⟨hU, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    by_cases hn : n < r
    · simp only [iterF_succ_lt _ n hn]
      set y := iterF (stC j) n (L, R) with hy
      unfold stC
      by_cases hc : (⟨n, hn⟩ : Fin r) = j
      · rw [if_pos hc]
        refine ⟨h1, h2, h3, fun h1j hU => ⟨(h4 h1j hU).1, fun i hi hin => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hin with h | h
        · exact (h4 h1j hU).2 i hi h
        · exact absurd ((Fin.ext h : i = ⟨n, hn⟩).trans hc) hi
      · rw [if_neg hc]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only; rw [addRow_mul, ← h1]
        · simp only; rw [det_addRow _ _ _ hc, h2]
        · simp only; ext b; rw [addRow_apply, if_neg (Ne.symm hc), h3]
        · intro h1j hU
          obtain ⟨hU', hz⟩ := h4 h1j hU
          refine ⟨?_, fun i hi hin => ?_⟩
          · intro c hcj i
            have hjc : j ≠ c := fun e => by rw [e] at hcj; exact lt_irrefl _ hcj
            simp only; rw [addRow_apply]
            by_cases hin : i = ⟨n, hn⟩
            · rw [if_pos hin, hU' c hcj, hU' c hcj j, if_neg hjc, hin]; ring
            · rw [if_neg hin]; exact hU' c hcj i
          · simp only; rw [addRow_apply]
            by_cases hin' : i = ⟨n, hn⟩
            · rw [if_pos hin', show y.1 j j = 1 by rw [h3]; exact h1j]; ring
            · rw [if_neg hin']
              rcases Nat.lt_succ_iff_lt_or_eq.1 hin with h | h
              · exact hz i hi h
              · exact absurd (Fin.ext h) hin'
    · simp only [iterF, hn, dite_false]
      exact ⟨h1, h2, h3, fun h1j hU => ⟨(h4 h1j hU).1, fun i hi hin => (h4 h1j hU).2 i hi (by omega)⟩⟩
def GInv (W : Matrix (Fin r) (Fin r) F) (j : ℕ) (t : MM F r × Bool) : Prop :=
  t.1.1 = t.1.2 * W ∧ (t.2 = true → UnitCols t.1.1 j) ∧ (IsUnit W.det → t.2 = true ∧ t.1.2.det ≠ 0)
theorem colStep_inv (W : Matrix (Fin r) (Fin r) F) (j : Fin r) (t : MM F r × Bool)
    (h : GInv W j t) : GInv W (j + 1) (colStep j t) := by
  obtain ⟨hLR, hU, hdet⟩ := h
  obtain ⟨a1, a2, a3, a4, a5⟩ := phA_inv W j t.1.1 t.1.2 hLR r
  set A := iterF (stA j) r (t.1.1, t.1.2) with hA
  have hphA : phA j t.1 = A := rfl
  set B := phB j A with hB
  have hB1 : B.1 = B.2 * W := by
    simp only [hB, phB]; rw [scaleRow_mul, ← a1]
  obtain ⟨c1, c2, c3, c4⟩ := phC_inv W j B.1 B.2 hB1 r
  have hcol : colStep j t = (iterF (stC j) r B, t.2 && decide (A.1 j j ≠ 0)) := by
    simp only [colStep, hphA]; rfl
  rw [hcol]
  refine ⟨c1, ?_, ?_⟩
  · intro hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hUA := a4 (hU hok.1)
    have hBjj : B.1 j j = 1 := by
      simp only [hB, phB]; rw [scaleRow_apply, if_pos rfl]; exact inv_mul_cancel₀ hok.2
    have hUB : UnitCols B.1 j := by
      intro c hcj i
      have hjc : j ≠ c := fun e => by rw [e] at hcj; exact lt_irrefl _ hcj
      simp only [hB, phB]; rw [scaleRow_apply]
      by_cases hij : i = j
      · rw [if_pos hij, hUA c hcj j, if_neg hjc, hij, if_neg hjc]; ring
      · rw [if_neg hij]; exact hUA c hcj i
    obtain ⟨hU', hz⟩ := c4 hBjj hUB
    intro c hcj i
    rcases Nat.lt_succ_iff_lt_or_eq.1 hcj with h | h
    · exact hU' c h i
    · have hc : c = j := Fin.ext h
      subst hc
      by_cases hij : i = c
      · subst hij; rw [if_pos rfl]
        have := congrFun c3 i; rw [this]; exact hBjj
      · rw [if_neg hij]; exact hz i hij i.isLt
  · intro hW
    obtain ⟨hok, hR⟩ := hdet hW
    have hUA := a4 (hU hok)
    have hAjj : A.1 j j ≠ 0 := by
      intro h0
      obtain ⟨h0j, hp⟩ := a5 h0
      have hdet0 : A.1.det = 0 := by
        apply det_zero_of_col A.1 j hUA
        intro i hi
        rcases lt_or_eq_of_le hi with h | h
        · rw [a3 i (ne_of_gt h)]; exact hp i h i.isLt
        · rw [← h]; exact h0
      rw [a1, det_mul, a2] at hdet0
      rcases mul_eq_zero.1 hdet0 with h | h
      · exact hR h
      · exact (isUnit_iff_ne_zero.1 hW) h
    refine ⟨by simp [hok, hAjj], ?_⟩
    rw [c2]
    simp only [hB, phB]
    rw [det_scaleRow, a2]
    exact mul_ne_zero (inv_ne_zero hAjj) hR
theorem gj_inv (W : Matrix (Fin r) (Fin r) F) (n : ℕ) (hn : n ≤ r) :
    GInv W n (iterF colStep n ((W, 1), true)) := by
  induction n with
  | zero =>
    refine ⟨by simp [iterF], fun _ c hc => absurd hc (Nat.not_lt_zero _), fun _ => ⟨rfl, by simp [iterF]⟩⟩
  | succ n ih =>
    rw [iterF_succ_lt _ n (by omega)]
    exact colStep_inv W ⟨n, by omega⟩ _ (ih (by omega))
theorem gjOut_eq (W : Matrix (Fin r) (Fin r) F) : gjOut W = W⁻¹ := by
  obtain ⟨hLR, hU, hdet⟩ := gj_inv W r le_rfl
  unfold gjOut gjPure
  split_ifs with hok
  · have hL1 : (iterF colStep r ((W, 1), true)).1.1 = 1 := by
      ext i c
      rw [hU hok c c.isLt i, one_apply]
    rw [hL1] at hLR
    exact (inv_eq_left_inv hLR.symm).symm
  · have : ¬ IsUnit W.det := fun hW => hok (hdet hW).1
    exact (nonsing_inv_apply_not_isUnit W this).symm
end ZamirInversion581.Mult.ZI.FGJ
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI.FGJ
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def ldS (b o col x : ℕ) : Stmt F :=
  .seq (.ins (.iadd 103 b o)) (.seq (.ins (.iadd 103 103 col)) (.seq (.ins (.load x 103)) (.ins (.iset0 103))))
def stS (b o col x : ℕ) : Stmt F :=
  .seq (.ins (.iadd 103 b o)) (.seq (.ins (.iadd 103 103 col)) (.seq (.ins (.store 103 x)) (.ins (.iset0 103))))
theorem ldS_spec (I : InversionOracle F) (b o col x : ℕ) (s : AS F)
    (hc : col ≠ 103) (hT : s.ireg 103 = 0) :
    evalA I (ldS b o col x) s =
      PMF.pure { s with reg := Function.update s.reg x (s.mem (s.ireg b + s.ireg o + s.ireg col)) } := by
  simp only [ldS, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
  congr 1
  apply as_eq
  · simp [Function.update_of_ne hc]
  · simp [Function.update_idem, hT]
  · rfl
theorem stS_spec (I : InversionOracle F) (b o col x : ℕ) (s : AS F)
    (hc : col ≠ 103) (hT : s.ireg 103 = 0) :
    evalA I (stS b o col x) s =
      PMF.pure { s with mem := Function.update s.mem (s.ireg b + s.ireg o + s.ireg col) (s.reg x) } := by
  simp only [stS, evalA_seq, evalA_ins, basicA, PMF.pure_bind]
  congr 1
  apply as_eq
  · rfl
  · simp [Function.update_idem, hT]
  · simp [Function.update_of_ne hc]
def axBody (b od os : ℕ) : Stmt F :=
  .seq (ldS b od 102 100) (.seq (ldS b os 102 101) (.seq (.ins (.mul 101 102 101))
    (.seq (.ins (.add 100 100 101)) (.seq (stS b od 102 100) (.seq (.ins (.const 100 0))
      (.ins (.const 101 0)))))))
def axS (rr b od os : ℕ) : Stmt F := .seq (.forUp 102 rr (axBody b od os)) (.ins (.iset0 102))
def pAdd {r : ℕ} (M : Matrix (Fin r) (Fin r) F) (i j : Fin r) (c : F) (k : ℕ) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun a l => if a = i ∧ (l : ℕ) < k then M i l + c * M j l else M a l
theorem pAdd_zero {r : ℕ} (M : Matrix (Fin r) (Fin r) F) (i j : Fin r) (c : F) : pAdd M i j c 0 = M := by
  ext a l; simp [pAdd]
theorem pAdd_full {r : ℕ} (M : Matrix (Fin r) (Fin r) F) (i j : Fin r) (c : F) :
    pAdd M i j c r = addRow M i j c := by
  ext a l; simp [pAdd, addRow_apply, l.isLt]
theorem pAdd_step {r : ℕ} (m : ℤ → F) (B : ℤ) (M : Matrix (Fin r) (Fin r) F) (i j : Fin r) (hij : i ≠ j)
    (c : F) (k : ℕ) (hk : k < r) :
    Function.update (wr r r m B (pAdd M i j c k)) (B + (r : ℤ) * ((i : ℕ) : ℤ) + (k : ℤ))
      (wr r r m B (pAdd M i j c k) (B + (r : ℤ) * ((i : ℕ) : ℤ) + (k : ℤ)) +
        c * wr r r m B (pAdd M i j c k) (B + (r : ℤ) * ((j : ℕ) : ℤ) + (k : ℤ))) =
      wr r r m B (pAdd M i j c (k + 1)) := by
  rw [wr_addr' r r m B _ i k i.isLt hk, wr_addr' r r m B _ j k j.isLt hk, wr_update' r r m B _ i k i.isLt hk]
  congr 1
  ext a l
  simp only [pAdd, Matrix.of_apply, Fin.eta, lt_irrefl, and_false, if_false, Ne.symm hij, false_and]
  by_cases ha : a = i
  · subst ha
    by_cases hl : (l : ℕ) = k
    · have : l = ⟨k, hk⟩ := Fin.ext hl
      subst this; simp
    · simp only [true_and, hl, and_false, if_false]
      by_cases hlk : (l : ℕ) < k
      · rw [if_pos hlk, if_pos (by omega)]
      · rw [if_neg hlk, if_neg (by omega)]
  · have : (a : ℕ) ≠ (i : ℕ) := fun e => ha (Fin.ext e)
    simp [ha, this]
noncomputable def axSt (s : AS F) (r : ℕ) (B : ℤ) (M : Matrix (Fin r) (Fin r) F) (i j : Fin r) (c : F) (k n : ℕ) : AS F :=
  { s with ireg := Function.update s.ireg 102 k, mem := wr r r s.mem B (pAdd M i j c n) }
theorem axS_spec (I : InversionOracle F) (rr b od os : ℕ) (s : AS F) (r : ℕ) (B : ℤ) (i j : Fin r)
    (hij : i ≠ j) (hr : s.ireg rr = r) (hB : s.ireg b = B) (hod : s.ireg od = (r : ℤ) * ((i : ℕ) : ℤ))
    (hos : s.ireg os = (r : ℤ) * ((j : ℕ) : ℤ))
    (hne : rr ≠ 102 ∧ b ≠ 102 ∧ b ≠ 103 ∧ od ≠ 102 ∧ od ≠ 103 ∧ os ≠ 102 ∧ os ≠ 103)
    (h102 : s.ireg 102 = 0) (h103 : s.ireg 103 = 0) (hx : s.reg 100 = 0) (hy : s.reg 101 = 0) :
    evalA I (axS rr b od os) s =
      PMF.pure { s with mem := wr r r s.mem B (addRow (rd r r s.mem B) i j (s.reg 102)) } := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := hne
  rw [axS, evalA_seq, evalA_forUp, hr, Int.toNat_natCast]
  have h0 : { s with ireg := Function.update s.ireg 102 0 } =
      axSt s r B (rd r r s.mem B) i j (s.reg 102) 0 0 := by
    apply as_eq
    · rfl
    · rfl
    · simp only [axSt]; rw [pAdd_zero, ← hB, wr_rd_self']
  rw [h0, loopA_chain _ 102 (fun k => axSt s r B (rd r r s.mem B) i j (s.reg 102) k k)
    (fun k => axSt s r B (rd r r s.mem B) i j (s.reg 102) k (k + 1)) r]
  · rw [PMF.pure_bind, evalA_ins, basicA]
    congr 1
    apply as_eq
    · rfl
    · simp only [axSt, Function.update_idem]; exact Function.update_eq_self_iff.2 h102.symm
    · simp only [axSt]; rw [pAdd_full]
  · intro k hk
    rw [axBody, evalA_seq, ldS_spec I _ _ _ _ _ (by norm_num) (by simp [axSt, h103]), PMF.pure_bind,
      evalA_seq, ldS_spec I _ _ _ _ _ (by norm_num) (by simp [axSt, h103]), PMF.pure_bind,
      evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_seq, evalA_ins, basicA, PMF.pure_bind,
      evalA_seq, stS_spec I _ _ _ _ _ (by norm_num) (by simp [axSt, h103]), PMF.pure_bind,
      evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_ins, basicA]
    congr 1
    apply as_eq
    · funext z
      simp only [axSt, Function.update_apply]
      split_ifs <;> simp_all
    · rfl
    · simp only [axSt, Function.update_of_ne n2, Function.update_of_ne n4, Function.update_of_ne n6,
        Function.update_self, hB, hod, hos]
      simp only [Function.update_apply, show (101 : ℕ) ≠ 100 by norm_num, show (100 : ℕ) ≠ 101 by norm_num,
        show (100 : ℕ) ≠ 102 by norm_num, show (101 : ℕ) ≠ 102 by norm_num, if_true, if_false]
      exact pAdd_step s.mem B _ i j hij _ k hk
  · intro k _
    apply as_eq
    · rfl
    · simp only [axSt, Function.update_idem, Function.update_self]; push_cast; rfl
    · rfl
def scBody (b o : ℕ) : Stmt F :=
  .seq (ldS b o 102 100) (.seq (.ins (.mul 100 102 100)) (.seq (stS b o 102 100) (.ins (.const 100 0))))
def scS (rr b o : ℕ) : Stmt F := .seq (.forUp 102 rr (scBody b o)) (.ins (.iset0 102))
def pSc {r : ℕ} (M : Matrix (Fin r) (Fin r) F) (i : Fin r) (c : F) (k : ℕ) : Matrix (Fin r) (Fin r) F :=
  Matrix.of fun a l => if a = i ∧ (l : ℕ) < k then c * M i l else M a l
theorem pSc_zero {r : ℕ} (M : Matrix (Fin r) (Fin r) F) (i : Fin r) (c : F) : pSc M i c 0 = M := by
  ext a l; simp [pSc]
theorem pSc_full {r : ℕ} (M : Matrix (Fin r) (Fin r) F) (i : Fin r) (c : F) :
    pSc M i c r = scaleRow M i c := by
  ext a l; simp [pSc, scaleRow_apply]
theorem pSc_step {r : ℕ} (m : ℤ → F) (B : ℤ) (M : Matrix (Fin r) (Fin r) F) (i : Fin r)
    (c : F) (k : ℕ) (hk : k < r) :
    Function.update (wr r r m B (pSc M i c k)) (B + (r : ℤ) * ((i : ℕ) : ℤ) + (k : ℤ))
      (c * wr r r m B (pSc M i c k) (B + (r : ℤ) * ((i : ℕ) : ℤ) + (k : ℤ))) =
      wr r r m B (pSc M i c (k + 1)) := by
  rw [wr_addr' r r m B _ i k i.isLt hk, wr_update' r r m B _ i k i.isLt hk]
  congr 1
  ext a l
  simp only [pSc, Matrix.of_apply, Fin.eta, lt_irrefl, and_false, if_false]
  by_cases ha : a = i
  · subst ha
    by_cases hl : (l : ℕ) = k
    · have : l = ⟨k, hk⟩ := Fin.ext hl
      subst this; simp
    · simp only [true_and, hl, and_false, if_false]
      by_cases hlk : (l : ℕ) < k
      · rw [if_pos hlk, if_pos (by omega)]
      · rw [if_neg hlk, if_neg (by omega)]
  · have : (a : ℕ) ≠ (i : ℕ) := fun e => ha (Fin.ext e)
    simp [ha, this]
noncomputable def scSt (s : AS F) (r : ℕ) (B : ℤ) (M : Matrix (Fin r) (Fin r) F) (i : Fin r) (c : F) (k n : ℕ) : AS F :=
  { s with ireg := Function.update s.ireg 102 k, mem := wr r r s.mem B (pSc M i c n) }
theorem scS_spec (I : InversionOracle F) (rr b o : ℕ) (s : AS F) (r : ℕ) (B : ℤ) (i : Fin r)
    (hr : s.ireg rr = r) (hB : s.ireg b = B) (ho : s.ireg o = (r : ℤ) * ((i : ℕ) : ℤ))
    (hne : rr ≠ 102 ∧ b ≠ 102 ∧ b ≠ 103 ∧ o ≠ 102 ∧ o ≠ 103)
    (h102 : s.ireg 102 = 0) (h103 : s.ireg 103 = 0) (hx : s.reg 100 = 0) :
    evalA I (scS rr b o) s =
      PMF.pure { s with mem := wr r r s.mem B (scaleRow (rd r r s.mem B) i (s.reg 102)) } := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := hne
  rw [scS, evalA_seq, evalA_forUp, hr, Int.toNat_natCast]
  have h0 : { s with ireg := Function.update s.ireg 102 0 } =
      scSt s r B (rd r r s.mem B) i (s.reg 102) 0 0 := by
    apply as_eq
    · rfl
    · rfl
    · simp only [scSt]; rw [pSc_zero, ← hB, wr_rd_self']
  rw [h0, loopA_chain _ 102 (fun k => scSt s r B (rd r r s.mem B) i (s.reg 102) k k)
    (fun k => scSt s r B (rd r r s.mem B) i (s.reg 102) k (k + 1)) r]
  · rw [PMF.pure_bind, evalA_ins, basicA]
    congr 1
    apply as_eq
    · rfl
    · simp only [scSt, Function.update_idem]; exact Function.update_eq_self_iff.2 h102.symm
    · simp only [scSt]; rw [pSc_full]
  · intro k hk
    rw [scBody, evalA_seq, ldS_spec I _ _ _ _ _ (by norm_num) (by simp [scSt, h103]), PMF.pure_bind,
      evalA_seq, evalA_ins, basicA, PMF.pure_bind,
      evalA_seq, stS_spec I _ _ _ _ _ (by norm_num) (by simp [scSt, h103]), PMF.pure_bind,
      evalA_ins, basicA]
    congr 1
    apply as_eq
    · funext z
      simp only [scSt, Function.update_apply]
      split_ifs <;> simp_all
    · rfl
    · simp only [scSt, Function.update_of_ne n2, Function.update_of_ne n4,
        Function.update_self, hB, ho]
      simp only [Function.update_apply, show (100 : ℕ) ≠ 102 by norm_num, if_true, if_false]
      exact pSc_step s.mem B _ i _ k hk
  · intro k _
    apply as_eq
    · rfl
    · simp only [scSt, Function.update_idem, Function.update_self]; push_cast; rfl
    · rfl
noncomputable def memLR (r : ℕ) (m : ℤ → F) (bg1 bg2 : ℤ) (L R : Matrix (Fin r) (Fin r) F) : ℤ → F :=
  wr r r (wr r r m bg2 R) bg1 L
theorem rd_memLR1 (r : ℕ) (m : ℤ → F) (bg1 bg2 : ℤ) (L R : Matrix (Fin r) (Fin r) F) :
    rd r r (memLR r m bg1 bg2 L R) bg1 = L := rd_wr_same _ _ _ _ _
theorem rd_memLR2 (r : ℕ) (m : ℤ → F) (bg1 bg2 : ℤ) (L R : Matrix (Fin r) (Fin r) F)
    (hd : Disj bg1 (r * r) bg2 (r * r)) : rd r r (memLR r m bg1 bg2 L R) bg2 = R := by
  rw [memLR, rd_wr_disj _ _ _ _ _ _ _ _ (disj_symm _ _ _ _ hd), rd_wr_same]
theorem wr_memLR1 (r : ℕ) (m : ℤ → F) (bg1 bg2 : ℤ) (L R L' : Matrix (Fin r) (Fin r) F) :
    wr r r (memLR r m bg1 bg2 L R) bg1 L' = memLR r m bg1 bg2 L' R := wr_wr' _ _ _ _ _ _
theorem wr_memLR2 (r : ℕ) (m : ℤ → F) (bg1 bg2 : ℤ) (L R R' : Matrix (Fin r) (Fin r) F)
    (hd : Disj bg1 (r * r) bg2 (r * r)) :
    wr r r (memLR r m bg1 bg2 L R) bg2 R' = memLR r m bg1 bg2 L R' := by
  rw [memLR, memLR, wr_comm' _ _ _ _ _ _ _ _ _ (disj_symm _ _ _ _ hd), wr_wr']
def ax2 (rr sg1 sg2 od os : ℕ) : Stmt F := .seq (axS rr sg1 od os) (axS rr sg2 od os)
def sc2 (rr sg1 sg2 o : ℕ) : Stmt F := .seq (scS rr sg1 o) (scS rr sg2 o)
theorem ax2_spec (I : InversionOracle F) (rr sg1 sg2 od os : ℕ) (u : AS F) (r : ℕ) (bg1 bg2 : ℤ)
    (m : ℤ → F) (L R : Matrix (Fin r) (Fin r) F) (i j : Fin r) (hij : i ≠ j)
    (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100) (hne : od ≠ 102 ∧ od ≠ 103 ∧ os ≠ 102 ∧ os ≠ 103)
    (hr : u.ireg rr = r) (h1 : u.ireg sg1 = bg1) (h2 : u.ireg sg2 = bg2)
    (hod : u.ireg od = (r : ℤ) * ((i : ℕ) : ℤ)) (hos : u.ireg os = (r : ℤ) * ((j : ℕ) : ℤ))
    (hd : Disj bg1 (r * r) bg2 (r * r)) (hmem : u.mem = memLR r m bg1 bg2 L R)
    (h102 : u.ireg 102 = 0) (h103 : u.ireg 103 = 0) (hx : u.reg 100 = 0) (hy : u.reg 101 = 0) :
    evalA I (ax2 rr sg1 sg2 od os) u = PMF.pure { u with mem := memLR r m bg1 bg2 (addRow L i j (u.reg 102)) (addRow R i j (u.reg 102)) } := by
  obtain ⟨p1, p2, p3⟩ := hp
  rw [ax2, evalA_seq, axS_spec I rr sg1 od os u r bg1 i j hij hr h1 hod hos
    (by omega) h102 h103 hx hy, PMF.pure_bind,
    axS_spec I rr sg2 od os { u with mem := wr r r u.mem bg1 (addRow (rd r r u.mem bg1) i j (u.reg 102)) } r bg2 i j hij hr h2 hod hos (by omega) h102 h103 hx hy]
  congr 1
  apply as_eq
  · rfl
  · rfl
  · simp only
    rw [hmem, rd_memLR1, wr_memLR1, rd_memLR2 _ _ _ _ _ _ hd, wr_memLR2 _ _ _ _ _ _ _ hd]
theorem sc2_spec (I : InversionOracle F) (rr sg1 sg2 o : ℕ) (u : AS F) (r : ℕ) (bg1 bg2 : ℤ)
    (m : ℤ → F) (L R : Matrix (Fin r) (Fin r) F) (i : Fin r)
    (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100) (hne : o ≠ 102 ∧ o ≠ 103)
    (hr : u.ireg rr = r) (h1 : u.ireg sg1 = bg1) (h2 : u.ireg sg2 = bg2)
    (ho : u.ireg o = (r : ℤ) * ((i : ℕ) : ℤ))
    (hd : Disj bg1 (r * r) bg2 (r * r)) (hmem : u.mem = memLR r m bg1 bg2 L R)
    (h102 : u.ireg 102 = 0) (h103 : u.ireg 103 = 0) (hx : u.reg 100 = 0) :
    evalA I (sc2 rr sg1 sg2 o) u = PMF.pure { u with mem := memLR r m bg1 bg2 (scaleRow L i (u.reg 102)) (scaleRow R i (u.reg 102)) } := by
  obtain ⟨p1, p2, p3⟩ := hp
  rw [sc2, evalA_seq, scS_spec I rr sg1 o u r bg1 i hr h1 ho (by omega) h102 h103 hx, PMF.pure_bind,
    scS_spec I rr sg2 o { u with mem := wr r r u.mem bg1 (scaleRow (rd r r u.mem bg1) i (u.reg 102)) } r bg2 i hr h2 ho (by omega) h102 h103 hx]
  congr 1
  apply as_eq
  · rfl
  · rfl
  · simp only
    rw [hmem, rd_memLR1, wr_memLR1, rd_memLR2 _ _ _ _ _ _ hd, wr_memLR2 _ _ _ _ _ _ _ hd]
end ZamirInversion581.Mult.ZI.FGJ
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FGJ
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def Aact (rr sg1 sg2 : ℕ) : Stmt F :=
  .seq (ldS sg1 105 100 100) (.ifEq 100 103
    (.seq (.ins (.const 100 0)) (.seq (.ins (.const 102 1)) (.seq (ax2 rr sg1 sg2 105 106) (.ins (.const 102 0)))))
    (.ins (.const 100 0)))
def Abody (rr sg1 sg2 : ℕ) : Stmt F :=
  .seq (.ifLe 101 100 .skip (Aact rr sg1 sg2)) (.ins (.iadd 106 106 rr))
def phaseA (rr sg1 sg2 : ℕ) : Stmt F :=
  .seq (.forUp 101 rr (Abody rr sg1 sg2)) (.seq (.ins (.iset0 101)) (.ins (.iset0 106)))
theorem memLR_read (r : ℕ) (m : ℤ → F) (bg1 bg2 : ℤ) (L R : Matrix (Fin r) (Fin r) F) (a b : Fin r) :
    memLR r m bg1 bg2 L R (bg1 + (r : ℤ) * ((a : ℕ) : ℤ) + ((b : ℕ) : ℤ)) = L a b := by
  show rd r r (memLR r m bg1 bg2 L R) bg1 a b = L a b
  rw [rd_memLR1]
theorem Aif_spec (I : InversionOracle F) (rr sg1 sg2 : ℕ) (u : AS F) (r : ℕ) (bg1 bg2 : ℤ)
    (m : ℤ → F) (A : MM F r) (j p : Fin r)
    (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100)
    (hr : u.ireg rr = r) (h1 : u.ireg sg1 = bg1) (h2 : u.ireg sg2 = bg2)
    (hJ : u.ireg 100 = ((j : ℕ) : ℤ)) (hOJ : u.ireg 105 = (r : ℤ) * ((j : ℕ) : ℤ))
    (hP : u.ireg 101 = ((p : ℕ) : ℤ)) (hOP : u.ireg 106 = (r : ℤ) * ((p : ℕ) : ℤ))
    (hd : Disj bg1 (r * r) bg2 (r * r)) (hmem : u.mem = memLR r m bg1 bg2 A.1 A.2)
    (h102 : u.ireg 102 = 0) (h103 : u.ireg 103 = 0) (hx : u.reg 100 = 0) (hy : u.reg 101 = 0)
    (hc : u.reg 102 = 0) (hZ : u.reg 103 = 0) :
    evalA I (.ifLe 101 100 .skip (Aact rr sg1 sg2)) u =
      PMF.pure { u with mem := memLR r m bg1 bg2 (stA j p A).1 (stA j p A).2 } := by
  obtain ⟨p1, p2, p3⟩ := hp
  rw [evalA_ifLe, hP, hJ]
  by_cases hpj : (p : ℕ) ≤ (j : ℕ)
  · rw [if_pos (by exact_mod_cast hpj), evalA_skip]
    have : ¬ (j < p ∧ A.1 j j = 0) := fun h => by
      have := h.1; rw [Fin.lt_def] at this; omega
    rw [stA, if_neg this, ← hmem]
  · rw [if_neg (by exact_mod_cast hpj), Aact, evalA_seq,
      ldS_spec I _ _ _ _ _ (by norm_num) h103, PMF.pure_bind, evalA_ifEq]
    simp only [Function.update_self, Function.update_of_ne (show (103 : ℕ) ≠ 100 by norm_num), hZ,
      h1, hOJ, hJ, hmem, memLR_read]
    have hjp : j ≠ p := fun e => hpj (by rw [e])
    have hjp' : j < p := by rw [Fin.lt_def]; omega
    by_cases h0 : A.1 j j = 0
    · rw [if_pos h0, evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_seq, evalA_ins, basicA,
        PMF.pure_bind, evalA_seq]
      rw [ax2_spec I rr sg1 sg2 105 106 _ r bg1 bg2 m A.1 A.2 j p hjp ⟨p1, p2, p3⟩ (by norm_num)
        ?_ ?_ ?_ ?_ ?_ hd ?_ ?_ ?_ ?_ ?_]
      · rw [PMF.pure_bind, evalA_ins, basicA, stA, if_pos ⟨hjp', h0⟩]
        congr 1
        apply as_eq
        · funext z
          simp only [Function.update_apply]
          split_ifs <;> simp_all
        · rfl
        · simp
      all_goals simp [hr, h1, h2, hOJ, hOP, h102, h103, hy]
    · rw [if_neg h0, evalA_ins, basicA, stA, if_neg (fun h => h0 h.2), ← hmem]
      congr 1
      apply as_eq
      · funext z
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      · rfl
      · rfl
noncomputable def SAst (s : AS F) (r : ℕ) (m : ℤ → F) (bg1 bg2 : ℤ) (X : MM F r) (k : ℕ) (off : ℤ) : AS F :=
  { s with ireg := Function.update (Function.update s.ireg 101 k) 106 off, mem := memLR r m bg1 bg2 X.1 X.2 }
theorem phaseA_spec (I : InversionOracle F) (rr sg1 sg2 : ℕ) (s : AS F) (r : ℕ) (bg1 bg2 : ℤ)
    (m : ℤ → F) (L R : Matrix (Fin r) (Fin r) F) (j : Fin r)
    (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100)
    (hr : s.ireg rr = r) (h1 : s.ireg sg1 = bg1) (h2 : s.ireg sg2 = bg2)
    (hJ : s.ireg 100 = ((j : ℕ) : ℤ)) (hOJ : s.ireg 105 = (r : ℤ) * ((j : ℕ) : ℤ))
    (h101 : s.ireg 101 = 0) (h106 : s.ireg 106 = 0)
    (hd : Disj bg1 (r * r) bg2 (r * r)) (hmem : s.mem = memLR r m bg1 bg2 L R)
    (h102 : s.ireg 102 = 0) (h103 : s.ireg 103 = 0) (hx : s.reg 100 = 0) (hy : s.reg 101 = 0)
    (hc : s.reg 102 = 0) (hZ : s.reg 103 = 0) :
    evalA I (phaseA rr sg1 sg2) s =
      PMF.pure { s with mem := memLR r m bg1 bg2 (phA j (L, R)).1 (phA j (L, R)).2 } := by
  obtain ⟨p1, p2, p3⟩ := hp
  rw [phaseA, evalA_seq, evalA_forUp, hr, Int.toNat_natCast]
  have h0 : { s with ireg := Function.update s.ireg 101 0 } =
      SAst s r m bg1 bg2 (iterF (stA j) 0 (L, R)) 0 ((r : ℤ) * ((0 : ℕ) : ℤ)) := by
    apply as_eq
    · rfl
    · funext z
      simp only [SAst, Function.update_apply]
      split_ifs <;> simp_all
    · simp only [SAst, iterF]; exact hmem
  rw [h0, loopA_chain _ 101 (fun k => SAst s r m bg1 bg2 (iterF (stA j) k (L, R)) k ((r : ℤ) * ((k : ℕ) : ℤ)))
    (fun k => SAst s r m bg1 bg2 (iterF (stA j) (k + 1) (L, R)) k ((r : ℤ) * ((k : ℕ) : ℤ) + r)) r]
  · rw [PMF.pure_bind, evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_ins, basicA]
    congr 1
    apply as_eq
    · rfl
    · funext z
      simp only [SAst, Function.update_apply]
      split_ifs <;> simp_all
    · rfl
  · intro k hk
    have hp1 : (101 : ℕ) ≠ rr := by omega
    have hp2 : (106 : ℕ) ≠ rr := by omega
    rw [Abody, evalA_seq, Aif_spec I rr sg1 sg2 _ r bg1 bg2 m (iterF (stA j) k (L, R)) j ⟨k, hk⟩
      ⟨p1, p2, p3⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd ?_ ?_ ?_ ?_ ?_ ?_ ?_]
    · rw [PMF.pure_bind, evalA_ins, basicA]
      congr 1
      apply as_eq
      · rfl
      · simp only [SAst, Function.update_self, Function.update_idem]
        rw [Function.update_of_ne (Ne.symm hp2), Function.update_of_ne (Ne.symm hp1), hr]
      · simp only [SAst]; rw [iterF_succ_lt _ k hk]
    all_goals simp [SAst, Function.update_apply, hr, h1, h2, hJ, hOJ, h102, h103, hx, hy, hc, hZ,
      show sg1 ≠ 101 by omega, show sg1 ≠ 106 by omega, show sg2 ≠ 101 by omega, show sg2 ≠ 106 by omega,
      show rr ≠ 101 by omega, show rr ≠ 106 by omega]
  · intro k _
    apply as_eq
    · rfl
    · funext z
      simp only [SAst, Function.update_apply]
      split_ifs <;> first | rfl | (push_cast; ring1) | simp_all
    · rfl
end ZamirInversion581.Mult.ZI.FGJ
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FGJ
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def phaseB (rr sg1 sg2 : ℕ) : Stmt F :=
  .seq (ldS sg1 105 100 100) (.seq (.ifEq 100 103 (.ins (.iset0 107)) .skip) (.seq (.ins (.inv 102 100))
    (.seq (.ins (.const 100 0)) (.seq (sc2 rr sg1 sg2 105) (.ins (.const 102 0))))))
theorem phaseB_spec (I : InversionOracle F) (rr sg1 sg2 : ℕ) (s : AS F) (r : ℕ) (bg1 bg2 : ℤ)
    (m : ℤ → F) (L R : Matrix (Fin r) (Fin r) F) (j : Fin r)
    (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100)
    (hr : s.ireg rr = r) (h1 : s.ireg sg1 = bg1) (h2 : s.ireg sg2 = bg2)
    (hJ : s.ireg 100 = ((j : ℕ) : ℤ)) (hOJ : s.ireg 105 = (r : ℤ) * ((j : ℕ) : ℤ))
    (hd : Disj bg1 (r * r) bg2 (r * r)) (hmem : s.mem = memLR r m bg1 bg2 L R)
    (h102 : s.ireg 102 = 0) (h103 : s.ireg 103 = 0) (hx : s.reg 100 = 0)
    (hc : s.reg 102 = 0) (hZ : s.reg 103 = 0) :
    evalA I (phaseB rr sg1 sg2) s =
      PMF.pure { s with ireg := Function.update s.ireg 107 (if L j j = 0 then 0 else s.ireg 107), mem := memLR r m bg1 bg2 (phB j (L, R)).1 (phB j (L, R)).2 } := by
  obtain ⟨p1, p2, p3⟩ := hp
  rw [phaseB, evalA_seq, ldS_spec I _ _ _ _ _ (by norm_num) h103, PMF.pure_bind, evalA_seq, evalA_ifEq]
  simp only [Function.update_self, Function.update_of_ne (show (103 : ℕ) ≠ 100 by norm_num), hZ,
    h1, hOJ, hJ, hmem, memLR_read]
  by_cases h0 : L j j = 0
  · rw [if_pos h0, evalA_ins, basicA, PMF.pure_bind, evalA_seq, evalA_ins, basicA, PMF.pure_bind,
      evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_seq]
    rw [sc2_spec I rr sg1 sg2 105 _ r bg1 bg2 m L R j ⟨p1, p2, p3⟩ (by norm_num)
      ?_ ?_ ?_ ?_ hd ?_ ?_ ?_ ?_]
    · rw [PMF.pure_bind, evalA_ins, basicA]
      congr 1
      apply as_eq
      · funext z
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      · simp [h0]
      · simp [phB, h0]
    all_goals simp [Function.update_apply, hr, h1, h2, hOJ, h102, h103,
      show sg1 ≠ 107 by omega, show sg2 ≠ 107 by omega, show rr ≠ 107 by omega]
  · rw [if_neg h0, evalA_skip, PMF.pure_bind, evalA_seq, evalA_ins, basicA, PMF.pure_bind,
      evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_seq]
    rw [sc2_spec I rr sg1 sg2 105 _ r bg1 bg2 m L R j ⟨p1, p2, p3⟩ (by norm_num)
      ?_ ?_ ?_ ?_ hd ?_ ?_ ?_ ?_]
    · rw [PMF.pure_bind, evalA_ins, basicA]
      congr 1
      apply as_eq
      · funext z
        simp only [Function.update_apply]
        split_ifs <;> simp_all
      · simp [h0]
      · simp [phB]
    all_goals simp [Function.update_apply, hr, h1, h2, hOJ, h102, h103]
def Cact (rr sg1 sg2 : ℕ) : Stmt F :=
  .seq (ldS sg1 106 100 100) (.seq (.ins (.sub 102 103 100)) (.seq (.ins (.const 100 0))
    (.seq (ax2 rr sg1 sg2 106 105) (.ins (.const 102 0)))))
def Cbody (rr sg1 sg2 : ℕ) : Stmt F :=
  .seq (.ifLe 101 100 (.ifLe 100 101 .skip (Cact rr sg1 sg2)) (Cact rr sg1 sg2)) (.ins (.iadd 106 106 rr))
def phaseC (rr sg1 sg2 : ℕ) : Stmt F :=
  .seq (.forUp 101 rr (Cbody rr sg1 sg2)) (.seq (.ins (.iset0 101)) (.ins (.iset0 106)))
theorem Cact_spec (I : InversionOracle F) (rr sg1 sg2 : ℕ) (u : AS F) (r : ℕ) (bg1 bg2 : ℤ)
    (m : ℤ → F) (A : MM F r) (j i : Fin r) (hij : i ≠ j)
    (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100)
    (hr : u.ireg rr = r) (h1 : u.ireg sg1 = bg1) (h2 : u.ireg sg2 = bg2)
    (hJ : u.ireg 100 = ((j : ℕ) : ℤ)) (hOJ : u.ireg 105 = (r : ℤ) * ((j : ℕ) : ℤ))
    (hOP : u.ireg 106 = (r : ℤ) * ((i : ℕ) : ℤ))
    (hd : Disj bg1 (r * r) bg2 (r * r)) (hmem : u.mem = memLR r m bg1 bg2 A.1 A.2)
    (h102 : u.ireg 102 = 0) (h103 : u.ireg 103 = 0) (hx : u.reg 100 = 0) (hy : u.reg 101 = 0)
    (hc : u.reg 102 = 0) (hZ : u.reg 103 = 0) :
    evalA I (Cact rr sg1 sg2) u =
      PMF.pure { u with mem := memLR r m bg1 bg2 (stC j i A).1 (stC j i A).2 } := by
  obtain ⟨p1, p2, p3⟩ := hp
  rw [Cact, evalA_seq, ldS_spec I _ _ _ _ _ (by norm_num) h103, PMF.pure_bind, evalA_seq, evalA_ins,
    basicA, PMF.pure_bind, evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_seq]
  simp only [Function.update_self, Function.update_of_ne (show (103 : ℕ) ≠ 100 by norm_num),
    Function.update_of_ne (show (103 : ℕ) ≠ 102 by norm_num), hZ, h1, hOP, hJ, hmem, memLR_read]
  rw [ax2_spec I rr sg1 sg2 106 105 _ r bg1 bg2 m A.1 A.2 i j hij ⟨p1, p2, p3⟩ (by norm_num)
    ?_ ?_ ?_ ?_ ?_ hd ?_ ?_ ?_ ?_ ?_]
  · rw [PMF.pure_bind, evalA_ins, basicA, stC, if_neg hij]
    congr 1
    apply as_eq
    · funext z
      simp only [Function.update_apply]
      split_ifs <;> simp_all
    · rfl
    · simp
  all_goals simp [hr, h1, h2, hOJ, hOP, h102, h103, hy]
theorem Cif_spec (I : InversionOracle F) (rr sg1 sg2 : ℕ) (u : AS F) (r : ℕ) (bg1 bg2 : ℤ)
    (m : ℤ → F) (A : MM F r) (j i : Fin r)
    (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100)
    (hr : u.ireg rr = r) (h1 : u.ireg sg1 = bg1) (h2 : u.ireg sg2 = bg2)
    (hJ : u.ireg 100 = ((j : ℕ) : ℤ)) (hOJ : u.ireg 105 = (r : ℤ) * ((j : ℕ) : ℤ))
    (hP : u.ireg 101 = ((i : ℕ) : ℤ)) (hOP : u.ireg 106 = (r : ℤ) * ((i : ℕ) : ℤ))
    (hd : Disj bg1 (r * r) bg2 (r * r)) (hmem : u.mem = memLR r m bg1 bg2 A.1 A.2)
    (h102 : u.ireg 102 = 0) (h103 : u.ireg 103 = 0) (hx : u.reg 100 = 0) (hy : u.reg 101 = 0)
    (hc : u.reg 102 = 0) (hZ : u.reg 103 = 0) :
    evalA I (.ifLe 101 100 (.ifLe 100 101 .skip (Cact rr sg1 sg2)) (Cact rr sg1 sg2)) u =
      PMF.pure { u with mem := memLR r m bg1 bg2 (stC j i A).1 (stC j i A).2 } := by
  rw [evalA_ifLe, evalA_ifLe, hP, hJ]
  by_cases hij : i = j
  · subst hij
    rw [if_pos le_rfl, if_pos le_rfl, evalA_skip, stC, if_pos rfl, ← hmem]
  · have hij' : (i : ℕ) ≠ (j : ℕ) := fun e => hij (Fin.ext e)
    have hC := Cact_spec I rr sg1 sg2 u r bg1 bg2 m A j i hij hp hr h1 h2 hJ hOJ hOP hd hmem
      h102 h103 hx hy hc hZ
    by_cases h1' : (i : ℕ) ≤ (j : ℕ)
    · have h2' : ¬ (((j : ℕ) : ℤ) ≤ ((i : ℕ) : ℤ)) := by
        intro h; apply hij'; have : (j : ℕ) ≤ i := by exact_mod_cast h
        omega
      rw [if_pos (by exact_mod_cast h1'), if_neg h2', hC]
    · rw [if_neg (by exact_mod_cast h1'), hC]
theorem phaseC_spec (I : InversionOracle F) (rr sg1 sg2 : ℕ) (s : AS F) (r : ℕ) (bg1 bg2 : ℤ)
    (m : ℤ → F) (L R : Matrix (Fin r) (Fin r) F) (j : Fin r)
    (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100)
    (hr : s.ireg rr = r) (h1 : s.ireg sg1 = bg1) (h2 : s.ireg sg2 = bg2)
    (hJ : s.ireg 100 = ((j : ℕ) : ℤ)) (hOJ : s.ireg 105 = (r : ℤ) * ((j : ℕ) : ℤ))
    (h101 : s.ireg 101 = 0) (h106 : s.ireg 106 = 0)
    (hd : Disj bg1 (r * r) bg2 (r * r)) (hmem : s.mem = memLR r m bg1 bg2 L R)
    (h102 : s.ireg 102 = 0) (h103 : s.ireg 103 = 0) (hx : s.reg 100 = 0) (hy : s.reg 101 = 0)
    (hc : s.reg 102 = 0) (hZ : s.reg 103 = 0) :
    evalA I (phaseC rr sg1 sg2) s =
      PMF.pure { s with mem := memLR r m bg1 bg2 (phC j (L, R)).1 (phC j (L, R)).2 } := by
  obtain ⟨p1, p2, p3⟩ := hp
  rw [phaseC, evalA_seq, evalA_forUp, hr, Int.toNat_natCast]
  have h0 : { s with ireg := Function.update s.ireg 101 0 } =
      SAst s r m bg1 bg2 (iterF (stC j) 0 (L, R)) 0 ((r : ℤ) * ((0 : ℕ) : ℤ)) := by
    apply as_eq
    · rfl
    · funext z
      simp only [SAst, Function.update_apply]
      split_ifs <;> simp_all
    · simp only [SAst, iterF]; exact hmem
  rw [h0, loopA_chain _ 101 (fun k => SAst s r m bg1 bg2 (iterF (stC j) k (L, R)) k ((r : ℤ) * ((k : ℕ) : ℤ)))
    (fun k => SAst s r m bg1 bg2 (iterF (stC j) (k + 1) (L, R)) k ((r : ℤ) * ((k : ℕ) : ℤ) + r)) r]
  · rw [PMF.pure_bind, evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_ins, basicA]
    congr 1
    apply as_eq
    · rfl
    · funext z
      simp only [SAst, Function.update_apply]
      split_ifs <;> simp_all
    · rfl
  · intro k hk
    have hp1 : (101 : ℕ) ≠ rr := by omega
    have hp2 : (106 : ℕ) ≠ rr := by omega
    rw [Cbody, evalA_seq, Cif_spec I rr sg1 sg2 _ r bg1 bg2 m (iterF (stC j) k (L, R)) j ⟨k, hk⟩
      ⟨p1, p2, p3⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd ?_ ?_ ?_ ?_ ?_ ?_ ?_]
    · rw [PMF.pure_bind, evalA_ins, basicA]
      congr 1
      apply as_eq
      · rfl
      · simp only [SAst, Function.update_self, Function.update_idem]
        rw [Function.update_of_ne (Ne.symm hp2), Function.update_of_ne (Ne.symm hp1), hr]
      · simp only [SAst]; rw [iterF_succ_lt _ k hk]
    all_goals simp [SAst, Function.update_apply, hr, h1, h2, hJ, hOJ, h102, h103, hx, hy, hc, hZ,
      show sg1 ≠ 101 by omega, show sg1 ≠ 106 by omega, show sg2 ≠ 101 by omega, show sg2 ≠ 106 by omega,
      show rr ≠ 101 by omega, show rr ≠ 106 by omega]
  · intro k _
    apply as_eq
    · rfl
    · funext z
      simp only [SAst, Function.update_apply]
      split_ifs <;> first | rfl | (push_cast; ring1) | simp_all
    · rfl
end ZamirInversion581.Mult.ZI.FGJ
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FGJ
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def colBody (rr sg1 sg2 : ℕ) : Stmt F :=
  .seq (phaseA rr sg1 sg2) (.seq (phaseB rr sg1 sg2) (.seq (phaseC rr sg1 sg2) (.ins (.iadd 105 105 rr))))
def mainLoop (rr sg1 sg2 : ℕ) : Stmt F :=
  .seq (.forUp 100 rr (colBody rr sg1 sg2)) (.seq (.ins (.iset0 100)) (.ins (.iset0 105)))
theorem colBody_spec (I : InversionOracle F) (rr sg1 sg2 : ℕ) (s : AS F) (r : ℕ) (bg1 bg2 : ℤ)
    (m : ℤ → F) (L R : Matrix (Fin r) (Fin r) F) (j : Fin r)
    (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100)
    (hr : s.ireg rr = r) (h1 : s.ireg sg1 = bg1) (h2 : s.ireg sg2 = bg2)
    (hJ : s.ireg 100 = ((j : ℕ) : ℤ)) (hOJ : s.ireg 105 = (r : ℤ) * ((j : ℕ) : ℤ))
    (h101 : s.ireg 101 = 0) (h106 : s.ireg 106 = 0)
    (hd : Disj bg1 (r * r) bg2 (r * r)) (hmem : s.mem = memLR r m bg1 bg2 L R)
    (h102 : s.ireg 102 = 0) (h103 : s.ireg 103 = 0) (hx : s.reg 100 = 0) (hy : s.reg 101 = 0)
    (hc : s.reg 102 = 0) (hZ : s.reg 103 = 0) :
    evalA I (colBody rr sg1 sg2) s =
      PMF.pure { s with ireg := Function.update (Function.update s.ireg 107 (if (phA j (L, R)).1 j j = 0 then 0 else s.ireg 107)) 105 ((r : ℤ) * ((j : ℕ) : ℤ) + r), mem := memLR r m bg1 bg2 (phC j (phB j (phA j (L, R)))).1 (phC j (phB j (phA j (L, R)))).2 } := by
  obtain ⟨p1, p2, p3⟩ := hp
  have q1 : (107 : ℕ) ≠ sg1 := by omega
  have q2 : (107 : ℕ) ≠ sg2 := by omega
  have q3 : (107 : ℕ) ≠ rr := by omega
  rw [colBody, evalA_seq, phaseA_spec I rr sg1 sg2 s r bg1 bg2 m L R j ⟨p1, p2, p3⟩ hr h1 h2 hJ hOJ
    h101 h106 hd hmem h102 h103 hx hy hc hZ, PMF.pure_bind, evalA_seq]
  rw [phaseB_spec I rr sg1 sg2 _ r bg1 bg2 m (phA j (L, R)).1 (phA j (L, R)).2 j ⟨p1, p2, p3⟩
    ?_ ?_ ?_ ?_ ?_ hd ?_ ?_ ?_ ?_ ?_ ?_]
  rotate_left
  · exact hr
  · exact h1
  · exact h2
  · exact hJ
  · exact hOJ
  · rfl
  · exact h102
  · exact h103
  · exact hx
  · exact hc
  · exact hZ
  rw [PMF.pure_bind, evalA_seq]
  rw [phaseC_spec I rr sg1 sg2 _ r bg1 bg2 m (phB j (phA j (L, R))).1 (phB j (phA j (L, R))).2 j
    ⟨p1, p2, p3⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd ?_ ?_ ?_ ?_ ?_ ?_ ?_]
  · rw [PMF.pure_bind, evalA_ins, basicA]
    congr 1
    apply as_eq
    · rfl
    · simp only [Function.update_of_ne (show (105 : ℕ) ≠ 107 by norm_num),
        Function.update_of_ne (Ne.symm q3), hr, hOJ]
    · rfl
  all_goals simp [Function.update_apply, hr, h1, h2, hJ, hOJ, h101, h106, h102, h103, q1, q2, q3,
    Ne.symm q1, Ne.symm q2, Ne.symm q3, hx, hy, hc, hZ]
theorem flag_step {r : ℕ} (j : Fin r) (t : MM F r × Bool) :
    (if (phA j t.1).1 j j = 0 then (0 : ℤ) else (if t.2 = true then 1 else 0)) =
      if (colStep j t).2 = true then 1 else 0 := by
  simp only [colStep, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : (phA j t.1).1 j j = 0
  · simp [h]
  · simp [h]
noncomputable def SJst (s : AS F) (r : ℕ) (m : ℤ → F) (bg1 bg2 : ℤ) (t : MM F r × Bool) (k : ℕ) (off : ℤ) :
    AS F :=
  { s with ireg := Function.update (Function.update (Function.update s.ireg 107 (if t.2 = true then 1 else 0)) 100 k) 105 off, mem := memLR r m bg1 bg2 t.1.1 t.1.2 }
theorem mainLoop_spec (I : InversionOracle F) (rr sg1 sg2 : ℕ) (s : AS F) (r : ℕ) (bg1 bg2 : ℤ)
    (m : ℤ → F) (t0 : MM F r × Bool)
    (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100)
    (hr : s.ireg rr = r) (h1 : s.ireg sg1 = bg1) (h2 : s.ireg sg2 = bg2)
    (h100 : s.ireg 100 = 0) (h105 : s.ireg 105 = 0) (h107 : s.ireg 107 = if t0.2 = true then 1 else 0)
    (h101 : s.ireg 101 = 0) (h106 : s.ireg 106 = 0)
    (hd : Disj bg1 (r * r) bg2 (r * r)) (hmem : s.mem = memLR r m bg1 bg2 t0.1.1 t0.1.2)
    (h102 : s.ireg 102 = 0) (h103 : s.ireg 103 = 0) (hx : s.reg 100 = 0) (hy : s.reg 101 = 0)
    (hc : s.reg 102 = 0) (hZ : s.reg 103 = 0) :
    evalA I (mainLoop rr sg1 sg2) s =
      PMF.pure { s with ireg := Function.update s.ireg 107 (if (iterF colStep r t0).2 = true then 1 else 0), mem := memLR r m bg1 bg2 (iterF colStep r t0).1.1 (iterF colStep r t0).1.2 } := by
  obtain ⟨p1, p2, p3⟩ := hp
  rw [mainLoop, evalA_seq, evalA_forUp, hr, Int.toNat_natCast]
  have h0 : { s with ireg := Function.update s.ireg 100 0 } =
      SJst s r m bg1 bg2 (iterF colStep 0 t0) 0 ((r : ℤ) * ((0 : ℕ) : ℤ)) := by
    apply as_eq
    · rfl
    · funext z
      simp only [SJst, Function.update_apply, iterF]
      split_ifs <;> simp_all
    · simp only [SJst, iterF]; exact hmem
  rw [h0, loopA_chain _ 100 (fun k => SJst s r m bg1 bg2 (iterF colStep k t0) k ((r : ℤ) * ((k : ℕ) : ℤ)))
    (fun k => SJst s r m bg1 bg2 (iterF colStep (k + 1) t0) k ((r : ℤ) * ((k : ℕ) : ℤ) + r)) r]
  · rw [PMF.pure_bind, evalA_seq, evalA_ins, basicA, PMF.pure_bind, evalA_ins, basicA]
    congr 1
    apply as_eq
    · rfl
    · funext z
      simp only [SJst, Function.update_apply]
      split_ifs <;> simp_all
    · rfl
  · intro k hk
    have q1 : (107 : ℕ) ≠ sg1 := by omega
    have q2 : (107 : ℕ) ≠ sg2 := by omega
    have q3 : (107 : ℕ) ≠ rr := by omega
    rw [colBody_spec I rr sg1 sg2 _ r bg1 bg2 m (iterF colStep k t0).1.1 (iterF colStep k t0).1.2
      ⟨k, hk⟩ ⟨p1, p2, p3⟩ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd ?_ ?_ ?_ ?_ ?_ ?_ ?_]
    · congr 1
      apply as_eq
      · rfl
      · have hfl := flag_step ⟨k, hk⟩ (iterF colStep k t0)
        rw [← iterF_succ_lt colStep k hk] at hfl
        funext z
        simp only [SJst, Function.update_apply]
        split_ifs <;> first | rfl | simp_all
      · simp only [SJst]; rw [iterF_succ_lt _ k hk]; rfl
    all_goals simp [SJst, Function.update_apply, hr, h1, h2, h101, h106, h102, h103, hx, hy, hc, hZ,
      show sg1 ≠ 100 by omega, show sg1 ≠ 105 by omega, show sg1 ≠ 107 by omega,
      show sg2 ≠ 100 by omega, show sg2 ≠ 105 by omega, show sg2 ≠ 107 by omega,
      show rr ≠ 100 by omega, show rr ≠ 105 by omega, show rr ≠ 107 by omega]
  · intro k _
    apply as_eq
    · rfl
    · funext z
      simp only [SJst, Function.update_apply]
      split_ifs <;> first | rfl | (push_cast; ring1) | simp_all
    · rfl
end ZamirInversion581.Mult.ZI.FGJ
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ZamirInversion581.Mult.ZI.FGJ
open ZamirInversion581.Mult ZamirInversion581.Mult.HL ZamirInversion581.Mult.ZI
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
theorem mainLoop_wI (rr sg1 sg2 : ℕ) : (mainLoop (F := F) rr sg1 sg2).wI ⊆ Finset.Ico 100 120 := by
  intro x hx
  simp [mainLoop, colBody, phaseA, phaseB, phaseC, Abody, Aact, Cbody, Cact, ax2, sc2, axS, scS,
    axBody, scBody, ldS, stS, Stmt.wI, insWI] at hx
  simp only [Finset.mem_Ico]
  omega
theorem mainLoop_wf (rr sg1 sg2 : ℕ) (hp : rr < 100 ∧ sg1 < 100 ∧ sg2 < 100) :
    (mainLoop (F := F) rr sg1 sg2).WF := by
  obtain ⟨p1, p2, p3⟩ := hp
  simp [mainLoop, colBody, phaseA, phaseB, phaseC, Abody, Aact, Cbody, Cact, ax2, sc2, axS, scS,
    axBody, scBody, ldS, stS, Stmt.WF, Stmt.wI, insWI, insBasic]
  omega
theorem mainLoop_okC (rr sg1 sg2 : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_rr : rr ∈ C) :
    (mainLoop (F := F) rr sg1 sg2).OkC C := by
  have n : ∀ x, 100 ≤ x → x ∉ C := fun x hx h => by have := hC x h; omega
  simp [mainLoop, colBody, phaseA, phaseB, phaseC, Abody, Aact, Cbody, Cact, ax2, sc2, axS, scS,
    axBody, scBody, ldS, stS, Stmt.OkC, insWI, h_rr,
    n 100 (by norm_num), n 101 (by norm_num), n 102 (by norm_num), n 103 (by norm_num),
    n 105 (by norm_num), n 106 (by norm_num), n 107 (by norm_num)]
section cost
variable (T : ℕ → ℝ) (env : ℕ → ℕ)
theorem tub_ldS (b o col x : ℕ) : (ldS b o col x : Stmt F).tub T env = 4 := by
  simp [ldS, Stmt.tub]; norm_num
theorem tub_stS (b o col x : ℕ) : (stS b o col x : Stmt F).tub T env = 4 := by
  simp [stS, Stmt.tub]; norm_num
theorem tub_ax2 (rr sg1 sg2 od os : ℕ) :
    (ax2 rr sg1 sg2 od os : Stmt F).tub T env = 6 + 38 * (env rr : ℝ) := by
  simp [ax2, axS, axBody, Stmt.tub, tub_ldS, tub_stS]; ring
theorem tub_sc2 (rr sg1 sg2 o : ℕ) :
    (sc2 rr sg1 sg2 o : Stmt F).tub T env = 6 + 26 * (env rr : ℝ) := by
  simp [sc2, scS, scBody, Stmt.tub, tub_ldS, tub_stS]; ring
theorem tub_phaseA_le (rr sg1 sg2 : ℕ) :
    (phaseA rr sg1 sg2 : Stmt F).tub T env ≤ 4 + (env rr : ℝ) * (21 + 38 * (env rr : ℝ)) := by
  have hR : (0 : ℝ) ≤ env rr := Nat.cast_nonneg _
  have hb : (Abody rr sg1 sg2 : Stmt F).tub T env ≤ 18 + 38 * (env rr : ℝ) := by
    simp only [Abody, Aact, Stmt.tub, tub_ldS, tub_ax2]
    simp only [max_def]
    split_ifs <;> simp [Stmt.tub] at * <;> nlinarith
  simp only [phaseA, Stmt.tub]
  have := mul_le_mul_of_nonneg_left (add_le_add_right hb 3) hR
  simp at *
  nlinarith
theorem tub_phaseC_le (rr sg1 sg2 : ℕ) :
    (phaseC rr sg1 sg2 : Stmt F).tub T env ≤ 4 + (env rr : ℝ) * (21 + 38 * (env rr : ℝ)) := by
  have hR : (0 : ℝ) ≤ env rr := Nat.cast_nonneg _
  have hb : (Cbody rr sg1 sg2 : Stmt F).tub T env ≤ 18 + 38 * (env rr : ℝ) := by
    simp only [Cbody, Cact, Stmt.tub, tub_ldS, tub_ax2]
    simp only [max_def]
    split_ifs <;> simp [Stmt.tub] at * <;> nlinarith
  simp only [phaseC, Stmt.tub]
  have := mul_le_mul_of_nonneg_left (add_le_add_right hb 3) hR
  simp at *
  nlinarith
theorem tub_phaseB_le (rr sg1 sg2 : ℕ) :
    (phaseB rr sg1 sg2 : Stmt F).tub T env ≤ 16 + 26 * (env rr : ℝ) := by
  simp only [phaseB, Stmt.tub, tub_ldS, tub_sc2]
  simp only [max_def]
  split_ifs <;> simp [Stmt.tub] at * <;> nlinarith
theorem tub_mainLoop_le (rr sg1 sg2 : ℕ) :
    (mainLoop rr sg1 sg2 : Stmt F).tub T env ≤
      4 + (env rr : ℝ) * (28 + 68 * (env rr : ℝ) + 76 * (env rr : ℝ) ^ 2) := by
  have hR : (0 : ℝ) ≤ env rr := Nat.cast_nonneg _
  have hb : (colBody rr sg1 sg2 : Stmt F).tub T env ≤ 25 + 68 * (env rr : ℝ) + 76 * (env rr : ℝ) ^ 2 := by
    have a := tub_phaseA_le (F := F) T env rr sg1 sg2
    have b := tub_phaseB_le (F := F) T env rr sg1 sg2
    have c := tub_phaseC_le (F := F) T env rr sg1 sg2
    simp only [colBody, Stmt.tub]
    simp at *
    nlinarith
  simp only [mainLoop, Stmt.tub]
  have := mul_le_mul_of_nonneg_left (add_le_add_right hb 3) hR
  simp at *
  nlinarith
end cost
end ZamirInversion581.Mult.ZI.FGJ
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def gjB (rr ss sd sg1 sg2 : ℕ) : Stmt F :=
  .seq (idSubB rr sg1 sg2) (.seq (copyB rr rr ss sg1) (.seq (.ins (.iinc 107)) (.seq (FGJ.mainLoop rr sg1 sg2)
    (.seq (.ifLe 107 108 (.seq (.ins (.iset0 107)) (zeroB rr rr sd)) (.seq (.ins (.iset0 107)) (copyB rr rr sg2 sd)))
      (.seq (zeroB rr rr sg1) (zeroB rr rr sg2))))))
theorem gjB_final_mem (r : ℕ) (m : ℤ → F) (bd bg1 bg2 : ℤ) (X L R : Matrix (Fin r) (Fin r) F)
    (hz1 : ∀ x, bg1 ≤ x → x < bg1 + r * r → m x = 0) (hz2 : ∀ x, bg2 ≤ x → x < bg2 + r * r → m x = 0)
    (hd4 : Disj bd (r * r) bg1 (r * r)) (hd5 : Disj bd (r * r) bg2 (r * r))
    (hd6 : Disj bg1 (r * r) bg2 (r * r)) :
    wr r r (wr r r (wr r r (FGJ.memLR r m bg1 bg2 L R) bd X) bg1 0) bg2 0 = wr r r m bd X := by
  unfold FGJ.memLR
  rw [FGJ.wr_comm' r r r r _ bd bg1 X L hd4, FGJ.wr_wr', FGJ.wr_comm' r r r r _ bd bg2 X R hd5,
    FGJ.wr_comm' r r r r _ bg1 bg2 0 R hd6, FGJ.wr_wr',
    FGJ.wr_comm' r r r r _ bg1 bd 0 X (FGJ.disj_symm _ _ _ _ hd4), FGJ.wr_zero_self r r m bg1 hz1,
    FGJ.wr_comm' r r r r _ bg2 bd 0 X (FGJ.disj_symm _ _ _ _ hd5), FGJ.wr_zero_self r r m bg2 hz2]
theorem gjB_spec (I : InversionOracle F) (rr ss sd sg1 sg2 : ℕ) (hp : rr < 100 ∧ ss < 100 ∧ sd < 100 ∧ sg1 < 100 ∧ sg2 < 100)
    (st : AS F) (r : ℕ) (bs bd bg1 bg2 : ℤ) (hr : st.ireg rr = r) (hs : st.ireg ss = bs) (hd : st.ireg sd = bd)
    (hg1 : st.ireg sg1 = bg1) (hg2 : st.ireg sg2 = bg2)
    (hT : TZ 100 120 st)
    (hz1 : ∀ x, bg1 ≤ x → x < bg1 + r * r → st.mem x = 0)
    (hz2 : ∀ x, bg2 ≤ x → x < bg2 + r * r → st.mem x = 0)
    (hd1 : Disj bs (r * r) bd (r * r)) (hd2 : Disj bs (r * r) bg1 (r * r)) (hd3 : Disj bs (r * r) bg2 (r * r))
    (hd4 : Disj bd (r * r) bg1 (r * r)) (hd5 : Disj bd (r * r) bg2 (r * r)) (hd6 : Disj bg1 (r * r) bg2 (r * r)) :
    evalA I (gjB rr ss sd sg1 sg2) st = PMF.pure { st with mem := wr r r st.mem bd (rd r r st.mem bs)⁻¹ } := by
  obtain ⟨p0, p1, p2, p3, p4⟩ := hp
  have tz : ∀ x, 100 ≤ x → x < 120 → st.ireg x = 0 := fun x a b => (hT x a b).1
  have tzr : ∀ x, 100 ≤ x → x < 120 → st.reg x = 0 := fun x a b => (hT x a b).2
  have q0 : rr ≠ 107 := by omega
  have q1 : sg1 ≠ 107 := by omega
  have q2 : sg2 ≠ 107 := by omega
  have q3 : sd ≠ 107 := by omega
  rw [gjB, FGJ.evalA_seq, idSubB_spec I rr sg1 sg2 ⟨p0, p3, p4⟩ st r bg1 bg2 hr hg1 hg2 hT hd6, PMF.pure_bind,
    FGJ.rd_zero_of r r st.mem bg1 hz1, sub_zero, FGJ.evalA_seq,
    copyB_spec I rr rr ss sg1 ⟨p0, p0, p1, p3⟩ { st with mem := wr r r st.mem bg2 1 } r r bs bg1 hr hr hs hg1 hT hd2,
    PMF.pure_bind]
  dsimp only
  rw [rd_wr_disj r r r r st.mem bg2 bs 1 hd3, FGJ.evalA_seq, FGJ.evalA_ins, basicA, PMF.pure_bind,
    FGJ.evalA_seq]
  dsimp only
  rw [FGJ.mainLoop_spec I rr sg1 sg2 _ r bg1 bg2 st.mem ((rd r r st.mem bs, 1), true) ⟨p0, p3, p4⟩
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hd6 ?_ ?_ ?_ ?_ ?_ ?_ ?_]
  · set G := FGJ.iterF FGJ.colStep r ((rd r r st.mem bs, (1 : Matrix (Fin r) (Fin r) F)), true) with hG
    have hout : (if G.2 = true then G.1.2 else 0) = (rd r r st.mem bs)⁻¹ := by
      rw [← FGJ.gjOut_eq]; rfl
    rw [PMF.pure_bind, FGJ.evalA_seq, FGJ.evalA_ifLe]
    dsimp only
    simp only [Function.update_self, Function.update_of_ne (show (108 : ℕ) ≠ 107 by norm_num),
      tz 108 (by norm_num) (by norm_num)]
    by_cases hok : G.2 = true
    · rw [if_pos hok] at hout ⊢
      rw [if_neg (by norm_num), FGJ.evalA_seq, FGJ.evalA_ins, basicA, PMF.pure_bind]
      rw [copyB_spec I rr rr sg2 sd ⟨p0, p0, p4, p2⟩ _ r r bg2 bd ?_ ?_ ?_ ?_ ?_
        (FGJ.disj_symm _ _ _ _ hd5)]
      · rw [PMF.pure_bind, FGJ.evalA_seq, zeroB_spec I rr rr sg1 ⟨p0, p0, p3⟩ _ r r bg1 ?_ ?_ ?_ ?_,
          PMF.pure_bind, zeroB_spec I rr rr sg2 ⟨p0, p0, p4⟩ _ r r bg2 ?_ ?_ ?_ ?_]
        · congr 1
          apply FGJ.as_eq
          · rfl
          · funext z
            simp only [Function.update_apply]
            split_ifs <;> simp_all
          · dsimp only
            rw [FGJ.rd_memLR2 _ _ _ _ _ _ hd6, gjB_final_mem r st.mem bd bg1 bg2 _ _ _ hz1 hz2 hd4 hd5 hd6, hout]
        all_goals first
          | rfl
          | (intro x hx1 hx2; dsimp only; simp only [Function.update_apply]; split_ifs <;> simp [tz x hx1 hx2, tzr x hx1 hx2])
          | (dsimp only; simp [Function.update_apply, hr, hg1, hg2, hd, q0, q1, q2, q3, tz, tzr])
      all_goals first
          | rfl
          | (intro x hx1 hx2; dsimp only; simp only [Function.update_apply]; split_ifs <;> simp [tz x hx1 hx2, tzr x hx1 hx2])
          | (dsimp only; simp [Function.update_apply, hr, hg1, hg2, hd, q0, q1, q2, q3, tz, tzr])
    · rw [if_neg hok] at hout ⊢
      rw [if_pos (by norm_num), FGJ.evalA_seq, FGJ.evalA_ins, basicA, PMF.pure_bind]
      rw [zeroB_spec I rr rr sd ⟨p0, p0, p2⟩ _ r r bd ?_ ?_ ?_ ?_]
      · rw [PMF.pure_bind, FGJ.evalA_seq, zeroB_spec I rr rr sg1 ⟨p0, p0, p3⟩ _ r r bg1 ?_ ?_ ?_ ?_,
          PMF.pure_bind, zeroB_spec I rr rr sg2 ⟨p0, p0, p4⟩ _ r r bg2 ?_ ?_ ?_ ?_]
        · congr 1
          apply FGJ.as_eq
          · rfl
          · funext z
            simp only [Function.update_apply]
            split_ifs <;> simp_all
          · dsimp only
            rw [gjB_final_mem r st.mem bd bg1 bg2 _ _ _ hz1 hz2 hd4 hd5 hd6, hout]
        all_goals first
          | rfl
          | (intro x hx1 hx2; dsimp only; simp only [Function.update_apply]; split_ifs <;> simp [tz x hx1 hx2, tzr x hx1 hx2])
          | (dsimp only; simp [Function.update_apply, hr, hg1, hg2, hd, q0, q1, q2, q3, tz, tzr])
      all_goals first
          | rfl
          | (intro x hx1 hx2; dsimp only; simp only [Function.update_apply]; split_ifs <;> simp [tz x hx1 hx2, tzr x hx1 hx2])
          | (dsimp only; simp [Function.update_apply, hr, hg1, hg2, hd, q0, q1, q2, q3, tz, tzr])
  all_goals first
          | rfl
          | (intro x hx1 hx2; dsimp only; simp only [Function.update_apply]; split_ifs <;> simp [tz x hx1 hx2, tzr x hx1 hx2])
          | (dsimp only; simp [Function.update_apply, hr, hg1, hg2, hd, q0, q1, q2, q3, tz, tzr])
theorem gjB_wf (rr ss sd sg1 sg2 : ℕ) (hp : rr < 100 ∧ ss < 100 ∧ sd < 100 ∧ sg1 < 100 ∧ sg2 < 100) : (gjB (F := F) rr ss sd sg1 sg2).WF := by
  obtain ⟨p0, p1, p2, p3, p4⟩ := hp
  simp only [gjB, Stmt.WF]
  exact ⟨idSubB_wf rr sg1 sg2 ⟨p0, p3, p4⟩, copyB_wf rr rr ss sg1 ⟨p0, p0, p1, p3⟩, rfl,
    FGJ.mainLoop_wf rr sg1 sg2 ⟨p0, p3, p4⟩, ⟨⟨rfl, zeroB_wf rr rr sd ⟨p0, p0, p2⟩⟩,
      ⟨rfl, copyB_wf rr rr sg2 sd ⟨p0, p0, p4, p2⟩⟩⟩, zeroB_wf rr rr sg1 ⟨p0, p0, p3⟩,
    zeroB_wf rr rr sg2 ⟨p0, p0, p4⟩⟩
theorem gjB_wI (rr ss sd sg1 sg2 : ℕ) : (gjB (F := F) rr ss sd sg1 sg2).wI ⊆ Finset.Ico 100 120 := by
  simp only [gjB, Stmt.wI, insWI, Finset.union_subset_iff]
  exact ⟨idSubB_wI rr sg1 sg2, copyB_wI rr rr ss sg1, by simp, FGJ.mainLoop_wI rr sg1 sg2,
    ⟨⟨by simp, zeroB_wI rr rr sd⟩, ⟨by simp, copyB_wI rr rr sg2 sd⟩⟩, zeroB_wI rr rr sg1, zeroB_wI rr rr sg2⟩
theorem gjB_okC (rr ss sd sg1 sg2 : ℕ) (C : Finset ℕ) (hC : ∀ x ∈ C, x < 100) (h_rr : rr ∈ C) :
    (gjB (F := F) rr ss sd sg1 sg2).OkC C := by
  have n : (107 : ℕ) ∉ C := fun h => by have := hC _ h; omega
  simp only [gjB, Stmt.OkC]
  refine ⟨idSubB_okC rr sg1 sg2 C hC h_rr, copyB_okC rr rr ss sg1 C hC h_rr h_rr, ⟨by simp [insWI, n], by simp⟩,
    FGJ.mainLoop_okC rr sg1 sg2 C hC h_rr, ⟨⟨⟨by simp [insWI, n], by simp⟩, zeroB_okC rr rr sd C hC h_rr h_rr⟩,
      ⟨⟨by simp [insWI, n], by simp⟩, copyB_okC rr rr sg2 sd C hC h_rr h_rr⟩⟩,
    zeroB_okC rr rr sg1 C hC h_rr h_rr, zeroB_okC rr rr sg2 C hC h_rr h_rr⟩
theorem gjB_tub (rr ss sd sg1 sg2 : ℕ) (T : ℕ → ℝ) (env : ℕ → ℕ) :
    (gjB (F := F) rr ss sd sg1 sg2).tub T env ≤ 200 * ((env rr : ℝ) + 1) * ((env rr : ℝ) + 1) * ((env rr : ℝ) + 1) := by
  have hR : (0 : ℝ) ≤ env rr := Nat.cast_nonneg _
  have a1 := idSubB_tub (F := F) rr sg1 sg2 T env
  have a2 := copyB_tub (F := F) rr rr ss sg1 T env
  have a3 := FGJ.tub_mainLoop_le (F := F) T env rr sg1 sg2
  have a4 := zeroB_tub (F := F) rr rr sd T env
  have a5 := copyB_tub (F := F) rr rr sg2 sd T env
  have a6 := zeroB_tub (F := F) rr rr sg1 T env
  have a7 := zeroB_tub (F := F) rr rr sg2 T env
  simp only [gjB, Stmt.tub]
  have hm : max (1 + (zeroB (F := F) rr rr sd).tub T env) (1 + (copyB (F := F) rr rr sg2 sd).tub T env) ≤
      1 + 20 * ((env rr : ℝ) + 1) * ((env rr : ℝ) + 1) := max_le (by linarith) (by linarith)
  nlinarith [mul_nonneg hR hR, mul_nonneg (mul_nonneg hR hR) hR]
end ZamirInversion581.Mult.ZI
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace ZamirInversion581.Mult.ZI
open ZamirInversion581.Mult ZamirInversion581.Mult.HL Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
structure InvSpec (I J : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) (inv : ℕ → ℕ → ℕ → Stmt F)
    (cost : ℕ → ℝ) : Prop where
  spec : ∀ rm ss sd : ℕ, rm ∈ constRegs → ss ∈ constRegs → sd ∈ constRegs →
    ∀ (st : AS F) (m : ℕ) (bs bd : ℤ), LayOK ly st → TZ 100 130 st →
    (∀ k ∈ ampRegions, RZ ly k st) → st.ireg rm = m → m ≤ 2 * ly.n →
    st.ireg ss = bs → st.ireg sd = bd →
    Outside ly bs (m * m) ampRegions → Outside ly bd (m * m) ampRegions → Disj bs (m * m) bd (m * m) →
    evalA I (inv rm ss sd) st = (J m (rd m m st.mem bs)).map fun W => { st with mem := wr m m st.mem bd W }
  wf : ∀ rm ss sd : ℕ, rm ∈ constRegs → ss ∈ constRegs → sd ∈ constRegs → (inv rm ss sd).WF
  wI : ∀ rm ss sd : ℕ, (inv rm ss sd).wI ⊆ Finset.Ico 100 130
  okC : ∀ rm ss sd : ℕ, rm ∈ constRegs → ss ∈ constRegs → sd ∈ constRegs → (inv rm ss sd).OkC constRegs
  tub : ∀ rm ss sd : ℕ, rm ∈ constRegs → ss ∈ constRegs → sd ∈ constRegs →
    (inv rm ss sd).tub T ly.env ≤ cost (ly.env rm)
def qInv (rm ss sd : ℕ) : Stmt F := Stmt.ins (Instr.query rm ss sd)
theorem qInv_spec (I : InversionOracle F) (ly : Lay) (T : ℕ → ℝ) :
    InvSpec I I ly T qInv (fun m => T m) where
  spec := by
    intro rm ss sd _ _ _ st m bs bd _ _ _ hm _ hs hd _ _ _
    show (I (st.ireg rm).toNat (readMat (st.ireg rm).toNat st.mem (st.ireg ss))).map
      (fun W => { st with mem := writeMat (st.ireg rm).toNat st.mem (st.ireg sd) W }) = _
    have hm' : (st.ireg rm).toNat = m := by rw [hm]; simp
    rw [hm', hs, hd, readMat_eq]
    congr 1
    funext W
    rw [writeMat_eq]
  wf := by intro rm ss sd _ _ _; rfl
  wI := by intro rm ss sd; simp [qInv, Stmt.wI, insWI]
  okC := by
    intro rm ss sd hrm _ _
    refine ⟨by simp [insWI], ?_⟩
    intro r a c h
    cases h
    exact hrm
  tub := by intro rm ss sd _ _ _; simp [qInv, Stmt.tub]
end ZamirInversion581.Mult.ZI
end


