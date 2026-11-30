-- Prove2me | Definitions.hex_58.hex_6d.Def_WSTreewidthMWIS_2_TreeDP
-- name    : WSTreewidthMWIS_2_TreeDP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:35:57.38588+00:00
-- url     : https://prove2.me/theorems/586d4510-e42c-46c3-a6e0-51a489f13379
-- title:
--   Tree-decomposition data and the dynamic-programming procedures for weighted independent set
-- statement:
--   Library module (part 2 of 5) supporting `WilliamsonShmoys.treewidth_mwis_ram_solver`.
--
--   It contains the abstract specification of the dynamic program for maximum-weight independent set over a rooted tree decomposition: for each node with bag $X$ and each independent subset $I\subseteq X$, the best weight of an independent set in the subtree that meets $X$ exactly in $I$. It also contains the procedures that build the decomposition tree in RAM memory, together with their correctness and step-count lemmas.
--
--   **Formalization Note.** These are definitions and lemmas only, with no `sorry`. Namespace `WSL`.
-- source:
--   Williamson & Shmoys, The Design of Approximation Algorithms (Cambridge Univ. Press, 2011), Section 10.2 (Baker's technique; dynamic programming over tree decompositions of bounded treewidth), and Robertson & Seymour, Graph Minors II (J. Algorithms 7, 1986) for balanced separators of graphs of bounded tree-width.

import Definitions.hex_69.hex_7c.Def_WSTreewidthMWIS_1_RAMCore
import Mathlib

-- ===== from Solutions/WS/Frame.lean =====
section
set_option autoImplicit false

namespace WSL

/-- `σ'` differs from `σ` only in variables satisfying `VP`, nat arrays satisfying `AP`; the heap
and all real data are unchanged. -/
structure Frame (VP AP : ℕ → Prop) (σ σ' : AState) : Prop where
  v : ∀ x, ¬ VP x → σ'.v x = σ.v x
  a : ∀ A, ¬ AP A → σ'.a A = σ.a A
  h : σ'.h = σ.h
  r : σ'.r = σ.r
  ra : σ'.ra = σ.ra
  rh : σ'.rh = σ.rh

namespace Frame
variable {VP AP : ℕ → Prop} {σ σ' σ'' : AState}

theorem refl (σ : AState) : Frame VP AP σ σ :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem trans (h1 : Frame VP AP σ σ') (h2 : Frame VP AP σ' σ'') : Frame VP AP σ σ'' :=
  ⟨fun x hx => (h2.v x hx).trans (h1.v x hx), fun A hA => (h2.a A hA).trans (h1.a A hA),
    h2.h.trans h1.h, h2.r.trans h1.r, h2.ra.trans h1.ra, h2.rh.trans h1.rh⟩

theorem mono {VP' AP' : ℕ → Prop} (h : Frame VP AP σ σ') (hv : ∀ x, VP x → VP' x)
    (ha : ∀ A, AP A → AP' A) : Frame VP' AP' σ σ' :=
  ⟨fun x hx => h.v x (fun h' => hx (hv x h')), fun A hA => h.a A (fun h' => hA (ha A h')),
    h.h, h.r, h.ra, h.rh⟩

theorem setV (h : Frame VP AP σ σ') (x c : ℕ) (hx : VP x) : Frame VP AP σ (σ'.setV x c) :=
  ⟨fun y hy => by
    simp [Function.update_of_ne (show y ≠ x from fun e => hy (e ▸ hx)), h.v y hy],
    fun A hA => by simp [h.a A hA], by simp [h.h], by simp [h.r], by simp [h.ra], by simp [h.rh]⟩

theorem setA (h : Frame VP AP σ σ') (A j c : ℕ) (hA : AP A) : Frame VP AP σ (σ'.setA A j c) :=
  ⟨fun y hy => by simp [h.v y hy],
    fun B hB => by
      simp [Function.update_of_ne (show B ≠ A from fun e => hB (e ▸ hA)), h.a B hB],
    by simp [h.h], by simp [h.r], by simp [h.ra], by simp [h.rh]⟩

theorem a_eq (h : Frame VP (fun _ => False) σ σ') : σ'.a = σ.a := funext fun A => h.a A id

theorem of_setV (x c : ℕ) (hx : VP x) : Frame VP AP σ (σ.setV x c) := (refl σ).setV x c hx

end Frame
end WSL
end

-- ===== from Solutions/WS/Phase1A.lean =====
section
/-! # Phase 1A: clean adjacency matrix, row starts, adjacency lists. -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

abbrev vX : ℕ := 62
abbrev vA : ℕ := 63
abbrev vC0 : ℕ := 64
abbrev v2 : ℕ := 65
abbrev v3 : ℕ := 66
abbrev vK0c : ℕ := 67
abbrev vKendc : ℕ := 68
abbrev vIDX : ℕ := 69
abbrev vT1 : ℕ := 70
abbrev vU : ℕ := 71
abbrev vV : ℕ := 72
abbrev vUN : ℕ := 73
abbrev vVN : ℕ := 74
abbrev vCT : ℕ := 75
abbrev vI1 : ℕ := 76
abbrev vI2 : ℕ := 77
abbrev vS : ℕ := 78

theorem aTIN1_lt (n : ℕ) : aTIN1 < (layout n).na := by simp [layout, NA]
theorem aTIN2_lt (n : ℕ) : aTIN2 < (layout n).na := by simp [layout, NA]
@[simp] theorem asize_TIN1 (n : ℕ) : (layout n).asize aTIN1 = min K0 (2 + nn n) - 3 := by
  simp [layout, asize]
@[simp] theorem asize_TIN2 (n : ℕ) : (layout n).asize aTIN2 = 2 + nn n - Kend := by
  simp [layout, asize]

/-- read the table bit at flat index `mem[vIDX]` into `vT` -/
def rdStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.addv vA vIDX v2 ;;
  .ite (L.cGt vK0c vA) (L.subv vX vA v3 ;; L.geta vT aTIN1 vX)
    (.ite (L.cGt vKendc vA) (L.subv vX vA vK0c ;; L.geta vT aPATCH vX)
      (L.subv vX vA vKendc ;; L.geta vT aTIN2 vX))

/-- The constants used by `rdStmt`. -/
structure RdConsts (σ : AState) : Prop where
  c0 : σ.v vC0 = 0
  c2 : σ.v v2 = 2
  c3 : σ.v v3 = 3
  k0 : σ.v vK0c = K0
  ke : σ.v vKendc = Kend

/-- The table views. -/
structure TblViews (n : ℕ) (edge : Fin n → Fin n → Bool) (σ : AState) : Prop where
  tin1 : ∀ j < asize n aTIN1, σ.a aTIN1 j = tbl n edge (j + 1)
  tin2 : ∀ j < asize n aTIN2, σ.a aTIN2 j = tbl n edge (Kend - 2 + j)
  patch : ∀ t < 101, σ.a aPATCH t = tbl n edge (K0 - 2 + t)

theorem runs_rd (n : ℕ) (edge : Fin n → Fin n → Bool) (σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (hC : RdConsts σ) (hT : TblViews n edge σ) (idx : ℕ)
    (hidx : σ.v vIDX = idx) (h1 : 1 ≤ idx) (h2 : idx < nn n) :
    Runs (rdStmt n) m (fun m' k => k ≤ 7 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v vT = tbl n edge idx ∧ (∀ x, x ≠ vA → x ≠ vX → x ≠ vT → σ'.v x = σ.v x) ∧
      σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  set L := layout n
  unfold rdStmt
  refine (runs_addv hL hR (writable n vA (by decide) (by decide)) (nv_lt n vIDX (by decide))
    (nv_lt n v2 (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  set σ1 := σ.setV vA (σ.v vIDX + σ.v v2)
  have hA1 : σ1.v vA = idx + 2 := by simp [σ1, hidx, hC.c2]
  have frame1 : ∀ x, x ≠ vA → σ1.v x = σ.v x := by
    intro x hx; simp [σ1, Function.update_of_ne hx]
  apply Runs.ite
  · intro hc
    rw [cGt_eval hL hR1 (nv_lt n vK0c (by decide)) (nv_lt n vA (by decide)), hA1,
      frame1 _ (by decide), hC.k0] at hc
    refine (runs_subv hL hR1 (writable n vX (by decide) (by decide)) (nv_lt n vA (by decide))
      (nv_lt n v3 (by decide))).then ?_
    rintro m2 _ ⟨rfl, hR2⟩
    refine (runs_geta hL hR2 (writable n vT (by decide) (by decide)) (aTIN1_lt n)
      (nv_lt n vX (by decide)) (by
        simp only [σ1, Function.update_apply] at hA1 ⊢; simp [L, hidx, hC.c2, hC.c3]
        unfold K0 at hc ⊢; omega)).mono ?_
    rintro m3 _ ⟨rfl, hR3⟩
    refine ⟨by omega, _, hR3, ?_, ?_, by simp [σ1], by simp [σ1], by simp [σ1], by simp [σ1],
      by simp [σ1]⟩
    · simp only [AState.setV_v, AState.setV_a, Function.update_self]
      simp only [σ1, AState.setV_v, Function.update_apply]
      simp [hidx, hC.c2, hC.c3]
      rw [hT.tin1 _ (by simp [asize]; unfold K0 at hc ⊢; omega)]
      congr 1; omega
    · intro x h1 h2 h3; simp [σ1, Function.update_apply, h1, h2, h3]
  · intro hc
    rw [cGt_eval hL hR1 (nv_lt n vK0c (by decide)) (nv_lt n vA (by decide)), hA1,
      frame1 _ (by decide), hC.k0] at hc
    apply Runs.ite
    · intro hc'
      rw [cGt_eval hL hR1 (nv_lt n vKendc (by decide)) (nv_lt n vA (by decide)), hA1,
        frame1 _ (by decide), hC.ke] at hc'
      refine (runs_subv hL hR1 (writable n vX (by decide) (by decide)) (nv_lt n vA (by decide))
        (nv_lt n vK0c (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      refine (runs_geta hL hR2 (writable n vT (by decide) (by decide)) (aPATCH_lt n)
        (nv_lt n vX (by decide)) (by
          simp only [σ1, Function.update_apply] at hA1 ⊢; simp [L, hidx, hC.c2, hC.k0]
          have e0 : K0 = 10102 := rfl; have e1 : Kend = 10203 := rfl
          omega)).mono ?_
      rintro m3 _ ⟨rfl, hR3⟩
      refine ⟨by omega, _, hR3, ?_, ?_, by simp [σ1], by simp [σ1], by simp [σ1], by simp [σ1],
        by simp [σ1]⟩
      · simp only [AState.setV_v, AState.setV_a, Function.update_self]
        simp only [σ1, AState.setV_v, Function.update_apply]
        simp [hidx, hC.c2, hC.k0]
        have e0 : K0 = 10102 := rfl; have e1 : Kend = 10203 := rfl
        rw [hT.patch _ (by omega), show K0 - 2 + (idx + 2 - K0) = idx by omega]
      · intro x h1 h2 h3; simp [σ1, Function.update_apply, h1, h2, h3]
    · intro hc'
      rw [cGt_eval hL hR1 (nv_lt n vKendc (by decide)) (nv_lt n vA (by decide)), hA1,
        frame1 _ (by decide), hC.ke] at hc'
      refine (runs_subv hL hR1 (writable n vX (by decide) (by decide)) (nv_lt n vA (by decide))
        (nv_lt n vKendc (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      refine (runs_geta hL hR2 (writable n vT (by decide) (by decide)) (aTIN2_lt n)
        (nv_lt n vX (by decide)) (by
          simp only [σ1, Function.update_apply] at hA1 ⊢; simp [L, hidx, hC.c2, hC.ke]
          have e0 : K0 = 10102 := rfl; have e1 : Kend = 10203 := rfl
          omega)).mono ?_
      rintro m3 _ ⟨rfl, hR3⟩
      refine ⟨by omega, _, hR3, ?_, ?_, by simp [σ1], by simp [σ1], by simp [σ1], by simp [σ1],
        by simp [σ1]⟩
      · simp only [AState.setV_v, AState.setV_a, Function.update_self]
        simp only [σ1, AState.setV_v, Function.update_apply]
        simp [hidx, hC.c2, hC.ke]
        have e0 : K0 = 10102 := rfl; have e1 : Kend = 10203 := rfl
        rw [hT.tin2 _ (by simp [asize]; omega), show Kend - 2 + (idx + 2 - Kend) = idx by omega]
      · intro x h1 h2 h3; simp [σ1, Function.update_apply, h1, h2, h3]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

def adjN (n : ℕ) (edge : Fin n → Fin n → Bool) (u v : ℕ) : Prop :=
  u ≠ v ∧ (tbl n edge (u * n + v) = 1 ∨ tbl n edge (v * n + u) = 1)

instance (n : ℕ) (edge : Fin n → Fin n → Bool) (u v : ℕ) : Decidable (adjN n edge u v) := by
  unfold adjN; infer_instance

def adjBit (n : ℕ) (edge : Fin n → Fin n → Bool) (u v : ℕ) : ℕ := if adjN n edge u v then 1 else 0

def neqStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.addv vIDX vI1 vC0 ;; rdStmt n ;; L.addv vT1 vT vC0 ;; L.addv vIDX vVN vU ;; rdStmt n ;;
  L.addv vS vT1 vT ;; .ite (L.cGt vS vC0) (L.setv vB 1) (L.setv vB 0)

def NVar (x : ℕ) : Prop := x = vIDX ∨ x = vA ∨ x = vX ∨ x = vT ∨ x = vT1 ∨ x = vS ∨ x = vB

theorem flat_ge_one (n u v : ℕ) (hu : u < n) (hv : v < n) (huv : u ≠ v) : 1 ≤ u * n + v := by
  rcases Nat.eq_zero_or_pos u with h | h
  · subst h; omega
  · have : n ≤ u * n := Nat.le_mul_of_pos_left n h
    omega

theorem flat_lt (n u v : ℕ) (hu : u < n) (hv : v < n) : u * n + v < nn n := by
  unfold nn
  have : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
  nlinarith

theorem runs_neq (n : ℕ) (edge : Fin n → Fin n → Bool) (σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (hC : RdConsts σ) (hT : TblViews n edge σ) (u v : ℕ)
    (hu : u < n) (hv : v < n) (huv : u ≠ v) (hI1 : σ.v vI1 = u * n + v)
    (hVN : σ.v vVN = v * n) (hU : σ.v vU = u) :
    Runs (neqStmt n) m (fun m' k => k ≤ 25 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v vB = adjBit n edge u v ∧ Frame NVar (fun _ => False) σ σ') := by
  have hL := layout_wf n
  set L := layout n
  unfold neqStmt
  refine (runs_addv hL hR (writable n vIDX (by decide) (by decide)) (nv_lt n vI1 (by decide))
    (nv_lt n vC0 (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  have hF1 : Frame NVar (fun _ => False) σ (σ.setV vIDX (σ.v vI1 + σ.v vC0)) :=
    Frame.of_setV _ _ (by simp [NVar])
  have hC1 : RdConsts (σ.setV vIDX (σ.v vI1 + σ.v vC0)) :=
    ⟨by simp [hC.c0], by simp [hC.c2], by simp [hC.c3], by simp [hC.k0], by simp [hC.ke]⟩
  have hT1 : TblViews n edge (σ.setV vIDX (σ.v vI1 + σ.v vC0)) := ⟨hT.tin1, hT.tin2, hT.patch⟩
  refine (runs_rd n edge _ m1 hR1 hC1 hT1 (u * n + v) (by simp [hI1, hC.c0])
    (flat_ge_one n u v hu hv huv) (flat_lt n u v hu hv)).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hT2v, hfr2, ha2, hh2, hr2, hra2, hrh2⟩
  have hF2 : Frame NVar (fun _ => False) σ σ2 := hF1.trans
    ⟨fun x hx => hfr2 x (fun e => hx (by simp [e, NVar])) (fun e => hx (by simp [e, NVar]))
      (fun e => hx (by simp [e, NVar])), fun A _ => by rw [ha2], hh2, hr2, hra2, hrh2⟩
  refine (runs_addv hL hR2 (writable n vT1 (by decide) (by decide)) (nv_lt n vT (by decide))
    (nv_lt n vC0 (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  set σ3 := σ2.setV vT1 (σ2.v vT + σ2.v vC0)
  have hσ3 : ∀ x, ¬ NVar x → σ3.v x = σ.v x := by
    intro x hx
    simp only [σ3, AState.setV_v]
    rw [Function.update_of_ne (fun e => hx (by simp [e, NVar])), hF2.v x hx]
  have hT1v : σ3.v vT1 = tbl n edge (u * n + v) := by
    simp [σ3, hT2v, hF2.v vC0 (by simp [NVar]), hC.c0]
  refine (runs_addv hL hR3 (writable n vIDX (by decide) (by decide)) (nv_lt n vVN (by decide))
    (nv_lt n vU (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  set σ4 := σ3.setV vIDX (σ3.v vVN + σ3.v vU)
  have hC4 : RdConsts σ4 :=
    ⟨by simp [σ4, hσ3 vC0 (by simp [NVar]), hC.c0], by simp [σ4, hσ3 v2 (by simp [NVar]), hC.c2],
      by simp [σ4, hσ3 v3 (by simp [NVar]), hC.c3], by simp [σ4, hσ3 vK0c (by simp [NVar]), hC.k0],
      by simp [σ4, hσ3 vKendc (by simp [NVar]), hC.ke]⟩
  have hT4 : TblViews n edge σ4 := by
    have ha3 : σ4.a = σ.a := by simp [σ4, σ3, hF2.a_eq]
    exact ⟨by rw [ha3]; exact hT.tin1, by rw [ha3]; exact hT.tin2, by rw [ha3]; exact hT.patch⟩
  refine (runs_rd n edge σ4 m4 hR4 hC4 hT4 (v * n + u)
    (by simp [σ4, hσ3 vVN (by simp [NVar]), hσ3 vU (by simp [NVar]), hVN, hU])
    (flat_ge_one n v u hv hu (Ne.symm huv)) (flat_lt n v u hv hu)).then ?_
  rintro m5 k5 ⟨hk5, σ5, hR5, hT5v, hfr5, ha5, hh5, hr5, hra5, hrh5⟩
  refine (runs_addv hL hR5 (writable n vS (by decide) (by decide)) (nv_lt n vT1 (by decide))
    (nv_lt n vT (by decide))).then ?_
  rintro m6 _ ⟨rfl, hR6⟩
  set σ6 := σ5.setV vS (σ5.v vT1 + σ5.v vT)
  have hS6 : σ6.v vS = tbl n edge (u * n + v) + tbl n edge (v * n + u) := by
    simp only [σ6, AState.setV_v, Function.update_self]
    rw [hfr5 vT1 (by decide) (by decide) (by decide), hT5v]
    simp [σ4, hT1v]
  have hC06 : σ6.v vC0 = 0 := by
    simp only [σ6, AState.setV_v]
    rw [Function.update_of_ne (by decide), hfr5 vC0 (by decide) (by decide) (by decide)]
    exact hC4.c0
  have hF6 : Frame NVar (fun _ => False) σ σ6 := by
    refine ⟨fun x hx => ?_, fun A _ => ?_, ?_, ?_, ?_, ?_⟩
    · simp only [σ6, AState.setV_v]
      rw [Function.update_of_ne (fun e => hx (by simp [e, NVar])),
        hfr5 x (fun e => hx (by simp [e, NVar])) (fun e => hx (by simp [e, NVar]))
          (fun e => hx (by simp [e, NVar]))]
      simp only [σ4, AState.setV_v]
      rw [Function.update_of_ne (fun e => hx (by simp [e, NVar])), hσ3 x hx]
    · simp [σ6, ha5, σ4, σ3, hF2.a]
    · simp [σ6, hh5, σ4, σ3, hF2.h]
    · simp [σ6, hr5, σ4, σ3, hF2.r]
    · simp [σ6, hra5, σ4, σ3, hF2.ra]
    · simp [σ6, hrh5, σ4, σ3, hF2.rh]
  have hb1 := tbl_le_one n edge (u * n + v)
  have hb2 := tbl_le_one n edge (v * n + u)
  apply Runs.ite
  · intro hc
    rw [cGt_eval hL hR6 (nv_lt n vS (by decide)) (nv_lt n vC0 (by decide)), hS6, hC06] at hc
    refine (runs_setv hL hR6 (writable n vB (by decide) (by decide)) 1).mono ?_
    rintro m7 _ ⟨rfl, hR7⟩
    refine ⟨by omega, _, hR7, ?_, hF6.setV vB 1 (by simp [NVar])⟩
    simp only [AState.setV_v, Function.update_self, adjBit]
    rw [if_pos (show adjN n edge u v from ⟨huv, by omega⟩)]
  · intro hc
    rw [cGt_eval hL hR6 (nv_lt n vS (by decide)) (nv_lt n vC0 (by decide)), hS6, hC06] at hc
    refine (runs_setv hL hR6 (writable n vB (by decide) (by decide)) 0).mono ?_
    rintro m7 _ ⟨rfl, hR7⟩
    refine ⟨by omega, _, hR7, ?_, hF6.setV vB 0 (by simp [NVar])⟩
    simp only [AState.setV_v, Function.update_self, adjBit]
    rw [if_neg (show ¬ adjN n edge u v from fun h => by rcases h with ⟨_, h | h⟩ <;> omega)]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

def nbrsUpTo (n : ℕ) (edge : Fin n → Fin n → Bool) (u v : ℕ) : List ℕ :=
  (List.range v).filter (fun x => decide (adjN n edge u x))

def nbrs (n : ℕ) (edge : Fin n → Fin n → Bool) (u : ℕ) : List ℕ := nbrsUpTo n edge u n

theorem nbrsUpTo_succ (n : ℕ) (edge : Fin n → Fin n → Bool) (u v : ℕ) :
    nbrsUpTo n edge u (v + 1) = nbrsUpTo n edge u v ++ (if adjN n edge u v then [v] else []) := by
  unfold nbrsUpTo
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : adjN n edge u v <;> simp [h]

theorem nbrsUpTo_length_le (n : ℕ) (edge : Fin n → Fin n → Bool) (u v : ℕ) :
    (nbrsUpTo n edge u v).length ≤ v := by
  unfold nbrsUpTo
  exact (List.length_filter_le _ _).trans (by simp)

def PArr (A : ℕ) : Prop := A = aADJ ∨ A = aNB ∨ A = aDEG ∨ A = aROW
def PVar (x : ℕ) : Prop := NVar x ∨ x = vI1 ∨ x = vI2 ∨ x = vU ∨ x = vV ∨ x = vUN ∨ x = vVN ∨
  x = vCT ∨ x = vC0 ∨ x = v2 ∨ x = v3 ∨ x = vK0c ∨ x = vKendc

structure RowOK (n : ℕ) (edge : Fin n → Fin n → Bool) (σ : AState) (u : ℕ) : Prop where
  row : σ.a aROW u = u * n
  deg : σ.a aDEG u = (nbrs n edge u).length
  nb : ∀ j (h : j < (nbrs n edge u).length), σ.a aNB (u * n + j) = (nbrs n edge u)[j]
  adj : ∀ v < n, σ.a aADJ (u * n + v) = adjBit n edge u v

structure AdjCtx (n : ℕ) (edge : Fin n → Fin n → Bool) (σ0 σ : AState) : Prop where
  fr : Frame PVar PArr σ0 σ
  N : σ.v vN = n
  C : RdConsts σ
  T : TblViews n edge σ

def adjBody (n : ℕ) : Stmt :=
  let L := layout n
  L.addv vI1 vUN vV ;;
  .ite (L.cLe vU vV) (.ite (L.cLe vV vU) (L.setv vB 0) (neqStmt n)) (neqStmt n) ;;
  L.seta aADJ vI1 vB ;;
  .ite (L.cGt vB vC0) (L.addv vI2 vUN vCT ;; L.seta aNB vI2 vV ;; L.incv vCT) .skip ;;
  L.addv vVN vVN vN

@[simp] theorem asize_ADJ (n : ℕ) : (layout n).asize aADJ = nn n := by
  simp [layout, asize, hsize, NA, aADJ, aNB, aPATCH, aPOW]
@[simp] theorem asize_NB (n : ℕ) : (layout n).asize aNB = nn n := by
  simp [layout, asize, hsize, NA, aADJ, aNB, aPATCH, aPOW]
@[simp] theorem asize_DEG (n : ℕ) : (layout n).asize aDEG = n := by
  simp [layout, asize, hsize, NA, aADJ, aNB, aPATCH, aPOW, aDEG]
@[simp] theorem asize_ROW (n : ℕ) : (layout n).asize aROW = n := by
  simp [layout, asize, hsize, NA, aADJ, aNB, aPATCH, aPOW, aROW]
theorem arr_lt (n A : ℕ) (h : A < 40) : A < (layout n).na := by simp [layout, NA]; omega

/-- After the `v`-th inner step of row `u`. -/
structure InnerInv (n : ℕ) (edge : Fin n → Fin n → Bool) (σ0 σ : AState) (u v : ℕ) : Prop where
  ctx : AdjCtx n edge σ0 σ
  UN : σ.v vUN = u * n
  VN : σ.v vVN = v * n
  U : σ.v vU = u
  CT : σ.v vCT = (nbrsUpTo n edge u v).length
  nb : ∀ j (h : j < (nbrsUpTo n edge u v).length), σ.a aNB (u * n + j) = (nbrsUpTo n edge u v)[j]
  adj : ∀ v' < v, σ.a aADJ (u * n + v') = adjBit n edge u v'
  done : ∀ u' < u, RowOK n edge σ u'

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

def bitBlock (n : ℕ) : Stmt :=
  .ite ((layout n).cLe vU vV) (.ite ((layout n).cLe vV vU) ((layout n).setv vB 0) (neqStmt n))
    (neqStmt n)

theorem runs_bitBlock (n : ℕ) (edge : Fin n → Fin n → Bool) (σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (hC : RdConsts σ) (hT : TblViews n edge σ) (u v : ℕ)
    (hu : u < n) (hv : v < n) (hI1 : σ.v vI1 = u * n + v)
    (hVN : σ.v vVN = v * n) (hU : σ.v vU = u) (hV : σ.v vV = v) :
    Runs (bitBlock n) m (fun m' k => k ≤ 30 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v vB = adjBit n edge u v ∧ Frame NVar (fun _ => False) σ σ') := by
  have hL := layout_wf n
  unfold bitBlock
  apply Runs.ite
  · intro h1
    rw [cLe_eval hL hR (nv_lt n vU (by decide)) (nv_lt n vV (by decide)), hU, hV] at h1
    apply Runs.ite
    · intro h2
      rw [cLe_eval hL hR (nv_lt n vV (by decide)) (nv_lt n vU (by decide)), hU, hV] at h2
      have huv : u = v := by omega
      refine (runs_setv hL hR (writable n vB (by decide) (by decide)) 0).mono ?_
      rintro m' _ ⟨rfl, hR'⟩
      refine ⟨by omega, _, hR', ?_, Frame.of_setV _ _ (by simp [NVar])⟩
      simp [adjBit, adjN, huv]
    · intro h2
      rw [cLe_eval hL hR (nv_lt n vV (by decide)) (nv_lt n vU (by decide)), hU, hV] at h2
      refine (runs_neq n edge σ m hR hC hT u v hu hv (by omega) hI1 hVN hU).mono ?_
      rintro m' k ⟨hk, hrest⟩
      exact ⟨by omega, hrest⟩
  · intro h1
    rw [cLe_eval hL hR (nv_lt n vU (by decide)) (nv_lt n vV (by decide)), hU, hV] at h1
    refine (runs_neq n edge σ m hR hC hT u v hu hv (by omega) hI1 hVN hU).mono ?_
    rintro m' k ⟨hk, hrest⟩
    exact ⟨by omega, hrest⟩

theorem RowOK.of_eq {n : ℕ} {edge : Fin n → Fin n → Bool} {σ σ' : AState} {u : ℕ}
    (h : RowOK n edge σ u) (hrow : σ'.a aROW u = σ.a aROW u) (hdeg : σ'.a aDEG u = σ.a aDEG u)
    (hnb : ∀ j < (nbrs n edge u).length, σ'.a aNB (u * n + j) = σ.a aNB (u * n + j))
    (hadj : ∀ v < n, σ'.a aADJ (u * n + v) = σ.a aADJ (u * n + v)) : RowOK n edge σ' u :=
  ⟨by rw [hrow, h.row], by rw [hdeg, h.deg], fun j hj => by rw [hnb j hj, h.nb j hj],
    fun v hv => by rw [hadj v hv, h.adj v hv]⟩

theorem row_index_lt (n u' u j : ℕ) (hu : u' < u) (hj : j < n) : u' * n + j < u * n := by
  have : (u' + 1) * n ≤ u * n := Nat.mul_le_mul_right n hu
  nlinarith

theorem nbrs_length_le (n : ℕ) (edge : Fin n → Fin n → Bool) (u : ℕ) :
    (nbrs n edge u).length ≤ n := nbrsUpTo_length_le n edge u n

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem runs_adjBody (n : ℕ) (edge : Fin n → Fin n → Bool) (σ0 σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (u v : ℕ) (hu : u < n) (hv : v < n)
    (hI : InnerInv n edge σ0 σ u v) (hV : σ.v vV = v) :
    Runs (adjBody n) m (fun m' k => k ≤ 45 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      InnerInv n edge σ0 σ' u (v + 1) ∧ σ'.v vV = v) := by
  have hL := layout_wf n
  set L := layout n
  unfold adjBody
  refine (runs_addv hL hR (writable n vI1 (by decide) (by decide)) (nv_lt n vUN (by decide))
    (nv_lt n vV (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  set σ1 := σ.setV vI1 (σ.v vUN + σ.v vV)
  have e1 : ∀ x, x ≠ vI1 → σ1.v x = σ.v x := fun x hx => by
    simp [σ1, Function.update_of_ne hx]
  have hC1 : RdConsts σ1 := ⟨by rw [e1 _ (by decide), hI.ctx.C.c0], by rw [e1 _ (by decide),
    hI.ctx.C.c2], by rw [e1 _ (by decide), hI.ctx.C.c3], by rw [e1 _ (by decide), hI.ctx.C.k0],
    by rw [e1 _ (by decide), hI.ctx.C.ke]⟩
  have hT1 : TblViews n edge σ1 := ⟨hI.ctx.T.tin1, hI.ctx.T.tin2, hI.ctx.T.patch⟩
  have hI1v : σ1.v vI1 = u * n + v := by simp [σ1, hI.UN, hV]
  refine (runs_bitBlock n edge σ1 m1 hR1 hC1 hT1 u v hu hv hI1v
    (by rw [e1 _ (by decide), hI.VN]) (by rw [e1 _ (by decide), hI.U])
    (by rw [e1 _ (by decide), hV])).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hB2, hF2⟩
  have e2 : ∀ x, ¬ NVar x → x ≠ vI1 → σ2.v x = σ.v x := fun x hx hx' => by
    rw [hF2.v x hx, e1 x hx']
  have ha2 : σ2.a = σ.a := by rw [hF2.a_eq]; rfl
  refine (runs_seta hL hR2 (arr_lt n aADJ (by decide)) (nv_lt n vI1 (by decide))
    (nv_lt n vB (by decide)) (by
      simp [L, hF2.v vI1 (by simp [NVar]), hI1v]; exact flat_lt n u v hu hv)).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  set σ3 := σ2.setA aADJ (σ2.v vI1) (σ2.v vB)
  have hI13 : σ2.v vI1 = u * n + v := by rw [hF2.v vI1 (by simp [NVar]), hI1v]
  -- common facts about σ3
  have hlen := nbrsUpTo_length_le n edge u v
  have hADJ3 : ∀ i, σ3.a aADJ i = if i = u * n + v then adjBit n edge u v else σ.a aADJ i := by
    intro i
    simp only [σ3, AState.setA_a, Function.update_self, Function.update_apply, hI13, hB2, ha2]
  have hoth3 : ∀ A, A ≠ aADJ → σ3.a A = σ.a A := by
    intro A hA; simp [σ3, Function.update_of_ne hA, ha2]
  apply Runs.seq
  apply Runs.ite
  · -- the vertex `v` is a neighbour: append it
    intro hc
    rw [cGt_eval hL hR3 (nv_lt n vB (by decide)) (nv_lt n vC0 (by decide))] at hc
    simp only [σ3, AState.setA_v] at hc
    rw [hB2, e2 vC0 (by simp [NVar]) (by decide), hI.ctx.C.c0] at hc
    have hadjuv : adjN n edge u v := by
      by_contra h; simp [adjBit, h] at hc
    refine (runs_addv hL hR3 (writable n vI2 (by decide) (by decide)) (nv_lt n vUN (by decide))
      (nv_lt n vCT (by decide))).then ?_
    rintro m4 _ ⟨rfl, hR4⟩
    have hUN3 : σ3.v vUN = u * n := by
      simp only [σ3, AState.setA_v]; rw [e2 _ (by simp [NVar]) (by decide), hI.UN]
    have hCT3 : σ3.v vCT = (nbrsUpTo n edge u v).length := by
      simp only [σ3, AState.setA_v]; rw [e2 _ (by simp [NVar]) (by decide), hI.CT]
    refine (runs_seta hL hR4 (arr_lt n aNB (by decide)) (nv_lt n vI2 (by decide))
      (nv_lt n vV (by decide)) (by
        simp [L, hUN3, hCT3]
        exact (flat_lt n u (nbrsUpTo n edge u v).length hu (by omega)))).then ?_
    rintro m5 _ ⟨rfl, hR5⟩
    refine (runs_incv hL hR5 (writable n vCT (by decide) (by decide))).mono ?_
    rintro m6 _ ⟨rfl, hR6⟩
    refine (runs_addv hL hR6 (writable n vVN (by decide) (by decide)) (nv_lt n vVN (by decide))
      (nv_lt n vN (by decide))).mono ?_
    rintro m7 _ ⟨rfl, hR7⟩
    set σ4 := σ3.setV vI2 (σ3.v vUN + σ3.v vCT)
    set σ5 := σ4.setA aNB (σ4.v vI2) (σ4.v vV)
    set σ6 := σ5.setV vCT (σ5.v vCT + 1)
    set σ7 := σ6.setV vVN (σ6.v vVN + σ6.v vN)
    have keep : ∀ x, ¬ NVar x → x ≠ vI1 → x ≠ vI2 → x ≠ vCT → x ≠ vVN → σ7.v x = σ.v x := by
      intro x h1 h2 h3 h4 h5
      simp only [σ7, σ6, σ5, σ4, σ3, AState.setV_v, AState.setA_v]
      rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
        e2 x h1 h2]
    have hV4 : σ4.v vV = v := by
      simp only [σ4, σ3, AState.setV_v, AState.setA_v]
      rw [Function.update_of_ne (by decide), e2 _ (by simp [NVar]) (by decide), hV]
    have hI24 : σ4.v vI2 = u * n + (nbrsUpTo n edge u v).length := by
      simp [σ4, hUN3, hCT3]
    have hNB7 : σ7.a aNB = Function.update (σ.a aNB) (u * n + (nbrsUpTo n edge u v).length) v := by
      simp only [σ7, σ6, σ5, AState.setV_a, AState.setA_a, Function.update_self, hI24, hV4]
      rw [show σ4.a aNB = σ.a aNB by simp [σ4, hoth3 aNB (by decide)]]
    have hoth7 : ∀ A, A ≠ aNB → σ7.a A = σ3.a A := by
      intro A hA; simp [σ7, σ6, σ5, σ4, Function.update_of_ne hA]
    have hlist := nbrsUpTo_succ n edge u v
    rw [if_pos hadjuv] at hlist
    have fr7 : Frame PVar PArr σ0 σ7 := by
      have f2 : Frame PVar PArr σ0 σ2 :=
        (hI.ctx.fr.setV vI1 _ (by simp [PVar])).trans (hF2.mono (fun x hx => Or.inl hx)
          (fun _ h => h.elim))
      exact ((((f2.setA aADJ _ _ (by simp [PArr])).setV vI2 _ (by simp [PVar])).setA aNB _ _
        (by simp [PArr])).setV vCT _ (by simp [PVar])).setV vVN _ (by simp [PVar])
    refine ⟨by omega, σ7, hR7, ?_, keep vV (by simp [NVar]) (by decide) (by decide) (by decide)
      (by decide) |>.trans hV⟩
    refine
      { ctx := ⟨fr7, by rw [keep vN (by simp [NVar]) (by decide) (by decide) (by decide)
            (by decide), hI.ctx.N], ⟨by rw [keep vC0 (by simp [NVar]) (by decide) (by decide)
            (by decide) (by decide), hI.ctx.C.c0], by rw [keep v2 (by simp [NVar]) (by decide)
            (by decide) (by decide) (by decide), hI.ctx.C.c2], by rw [keep v3 (by simp [NVar])
            (by decide) (by decide) (by decide) (by decide), hI.ctx.C.c3], by rw [keep vK0c
            (by simp [NVar]) (by decide) (by decide) (by decide) (by decide), hI.ctx.C.k0],
            by rw [keep vKendc (by simp [NVar]) (by decide) (by decide) (by decide) (by decide),
            hI.ctx.C.ke]⟩,
            ⟨fun j hj => by rw [hoth7 _ (by decide), hoth3 _ (by decide)]; exact hI.ctx.T.tin1 j hj,
             fun j hj => by rw [hoth7 _ (by decide), hoth3 _ (by decide)]; exact hI.ctx.T.tin2 j hj,
             fun j hj => by rw [hoth7 _ (by decide), hoth3 _ (by decide)]; exact hI.ctx.T.patch j hj⟩⟩
        UN := by rw [keep vUN (by simp [NVar]) (by decide) (by decide) (by decide) (by decide), hI.UN]
        VN := by
          have keep6 : ∀ x, ¬ NVar x → x ≠ vI1 → x ≠ vI2 → x ≠ vCT → σ6.v x = σ.v x := by
            intro x h1 h2 h3 h4
            simp only [σ6, σ5, σ4, σ3, AState.setV_v, AState.setA_v]
            rw [Function.update_of_ne h4, Function.update_of_ne h3, e2 x h1 h2]
          simp only [σ7, AState.setV_v, Function.update_self]
          rw [keep6 vVN (by simp [NVar]) (by decide) (by decide) (by decide),
            keep6 vN (by simp [NVar]) (by decide) (by decide) (by decide), hI.VN, hI.ctx.N]
          ring
        U := by rw [keep vU (by simp [NVar]) (by decide) (by decide) (by decide) (by decide), hI.U]
        CT := by
          simp only [σ7, σ6, AState.setV_v, Function.update_self]
          rw [Function.update_of_ne (by decide), Function.update_self]
          simp only [σ5, σ4, AState.setA_v, AState.setV_v]
          rw [Function.update_of_ne (by decide), hCT3, hlist, List.length_append]
          rfl
        nb := by
          intro j hj
          rw [hNB7]
          have hj' : j < (nbrsUpTo n edge u v).length + 1 := by
            rw [hlist] at hj; simpa using hj
          simp only [hlist]
          by_cases hjl : j = (nbrsUpTo n edge u v).length
          · subst hjl; simp
          · rw [Function.update_of_ne (by omega), List.getElem_append_left (by omega)]
            exact hI.nb j (by omega)
        adj := by
          intro v' hv'
          rw [hoth7 _ (by decide), hADJ3]
          by_cases hvv : v' = v
          · subst hvv; simp
          · rw [if_neg (by omega)]; exact hI.adj v' (by omega)
        done := by
          intro u' hu'
          refine (hI.done u' hu').of_eq (by rw [hoth7 _ (by decide), hoth3 _ (by decide)])
            (by rw [hoth7 _ (by decide), hoth3 _ (by decide)]) ?_ ?_
          · intro j hj
            rw [hNB7, Function.update_of_ne]
            have := row_index_lt n u' u j hu' (by have := nbrs_length_le n edge u'; omega)
            omega
          · intro v' hv'
            rw [hoth7 _ (by decide), hADJ3, if_neg]
            have := row_index_lt n u' u v' hu' hv'
            omega }
  · intro hc
    rw [cGt_eval hL hR3 (nv_lt n vB (by decide)) (nv_lt n vC0 (by decide))] at hc
    simp only [σ3, AState.setA_v] at hc
    rw [hB2, e2 vC0 (by simp [NVar]) (by decide), hI.ctx.C.c0] at hc
    have hadjuv : ¬ adjN n edge u v := by
      intro h; simp [adjBit, h] at hc
    refine Runs.skip ?_
    refine (runs_addv hL hR3 (writable n vVN (by decide) (by decide)) (nv_lt n vVN (by decide))
      (nv_lt n vN (by decide))).mono ?_
    rintro m4 _ ⟨rfl, hR4⟩
    set σ4 := σ3.setV vVN (σ3.v vVN + σ3.v vN)
    have keep : ∀ x, ¬ NVar x → x ≠ vI1 → x ≠ vVN → σ4.v x = σ.v x := by
      intro x h1 h2 h3
      simp only [σ4, σ3, AState.setV_v, AState.setA_v]
      rw [Function.update_of_ne h3, e2 x h1 h2]
    have hlist := nbrsUpTo_succ n edge u v
    rw [if_neg hadjuv, List.append_nil] at hlist
    have hoth4 : ∀ A, σ4.a A = σ3.a A := fun A => rfl
    have fr4 : Frame PVar PArr σ0 σ4 := by
      have f2 : Frame PVar PArr σ0 σ2 :=
        (hI.ctx.fr.setV vI1 _ (by simp [PVar])).trans (hF2.mono (fun x hx => Or.inl hx)
          (fun _ h => h.elim))
      exact (f2.setA aADJ _ _ (by simp [PArr])).setV vVN _ (by simp [PVar])
    refine ⟨by omega, σ4, hR4, ?_, keep vV (by simp [NVar]) (by decide) (by decide) |>.trans hV⟩
    refine
      { ctx := ⟨fr4, by rw [keep vN (by simp [NVar]) (by decide) (by decide), hI.ctx.N],
            ⟨by rw [keep vC0 (by simp [NVar]) (by decide) (by decide), hI.ctx.C.c0],
             by rw [keep v2 (by simp [NVar]) (by decide) (by decide), hI.ctx.C.c2],
             by rw [keep v3 (by simp [NVar]) (by decide) (by decide), hI.ctx.C.c3],
             by rw [keep vK0c (by simp [NVar]) (by decide) (by decide), hI.ctx.C.k0],
             by rw [keep vKendc (by simp [NVar]) (by decide) (by decide), hI.ctx.C.ke]⟩,
            ⟨fun j hj => by rw [hoth4, hoth3 _ (by decide)]; exact hI.ctx.T.tin1 j hj,
             fun j hj => by rw [hoth4, hoth3 _ (by decide)]; exact hI.ctx.T.tin2 j hj,
             fun j hj => by rw [hoth4, hoth3 _ (by decide)]; exact hI.ctx.T.patch j hj⟩⟩
        UN := by rw [keep vUN (by simp [NVar]) (by decide) (by decide), hI.UN]
        VN := by
          simp only [σ4, AState.setV_v, Function.update_self]
          have k3 : ∀ x, ¬ NVar x → x ≠ vI1 → σ3.v x = σ.v x := by
            intro x h1 h2; simp only [σ3, AState.setA_v]; exact e2 x h1 h2
          rw [k3 vVN (by simp [NVar]) (by decide), k3 vN (by simp [NVar]) (by decide), hI.VN,
            hI.ctx.N]
          ring
        U := by rw [keep vU (by simp [NVar]) (by decide) (by decide), hI.U]
        CT := by rw [keep vCT (by simp [NVar]) (by decide) (by decide), hI.CT, hlist]
        nb := by
          intro j hj
          rw [hoth4, hoth3 _ (by decide)]
          simp only [hlist] at hj ⊢
          exact hI.nb j hj
        adj := by
          intro v' hv'
          rw [hoth4, hADJ3]
          by_cases hvv : v' = v
          · subst hvv; simp
          · rw [if_neg (by omega)]; exact hI.adj v' (by omega)
        done := by
          intro u' hu'
          refine (hI.done u' hu').of_eq (by rw [hoth4, hoth3 _ (by decide)])
            (by rw [hoth4, hoth3 _ (by decide)]) (fun j _ => by rw [hoth4, hoth3 _ (by decide)]) ?_
          · intro v' hv'
            rw [hoth4, hADJ3, if_neg]
            have := row_index_lt n u' u v' hu' hv'
            omega }

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

def rowBody (n : ℕ) : Stmt :=
  let L := layout n
  L.setv vCT 0 ;; L.setv vVN 0 ;; L.forUpA vV vN (adjBody n) ;;
  L.seta aDEG vU vCT ;; L.seta aROW vU vUN ;; L.addv vUN vUN vN

structure OuterInv (n : ℕ) (edge : Fin n → Fin n → Bool) (σ0 σ : AState) (u : ℕ) : Prop where
  ctx : AdjCtx n edge σ0 σ
  UN : σ.v vUN = u * n
  done : ∀ u' < u, RowOK n edge σ u'

theorem AdjCtx.setV {n : ℕ} {edge : Fin n → Fin n → Bool} {σ0 σ : AState} (h : AdjCtx n edge σ0 σ)
    (x c : ℕ) (hx : PVar x) (hC : x ≠ vC0 ∧ x ≠ v2 ∧ x ≠ v3 ∧ x ≠ vK0c ∧ x ≠ vKendc) (hN : x ≠ vN) :
    AdjCtx n edge σ0 (σ.setV x c) :=
  ⟨h.fr.setV x c hx, by simp [Function.update_of_ne hN.symm, h.N],
    ⟨by simp [Function.update_of_ne hC.1.symm, h.C.c0],
     by simp [Function.update_of_ne hC.2.1.symm, h.C.c2],
     by simp [Function.update_of_ne hC.2.2.1.symm, h.C.c3],
     by simp [Function.update_of_ne hC.2.2.2.1.symm, h.C.k0],
     by simp [Function.update_of_ne hC.2.2.2.2.symm, h.C.ke]⟩,
    ⟨h.T.tin1, h.T.tin2, h.T.patch⟩⟩

theorem RowOK.setV {n : ℕ} {edge : Fin n → Fin n → Bool} {σ : AState} {u : ℕ}
    (h : RowOK n edge σ u) (x c : ℕ) : RowOK n edge (σ.setV x c) u :=
  ⟨h.row, h.deg, h.nb, h.adj⟩

theorem InnerInv.setV_vV {n : ℕ} {edge : Fin n → Fin n → Bool} {σ0 σ : AState} {u v : ℕ}
    (h : InnerInv n edge σ0 σ u v) (c : ℕ) : InnerInv n edge σ0 (σ.setV vV c) u v :=
  ⟨h.ctx.setV vV c (by simp [PVar]) (by decide) (by decide),
    by simp [Function.update_of_ne (show vUN ≠ vV by decide), h.UN],
    by simp [Function.update_of_ne (show vVN ≠ vV by decide), h.VN],
    by simp [Function.update_of_ne (show vU ≠ vV by decide), h.U],
    by simp [Function.update_of_ne (show vCT ≠ vV by decide), h.CT],
    h.nb, h.adj, fun u' hu' => (h.done u' hu').setV vV c⟩

theorem runs_rowBody (n : ℕ) (edge : Fin n → Fin n → Bool) (σ0 σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (u : ℕ) (hu : u < n) (hI : OuterInv n edge σ0 σ u)
    (hU : σ.v vU = u) :
    Runs (rowBody n) m (fun m' k => k ≤ 48 * n + 9 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      OuterInv n edge σ0 σ' (u + 1) ∧ σ'.v vU = u) := by
  have hL := layout_wf n
  set L := layout n
  unfold rowBody
  refine (runs_setv hL hR (writable n vCT (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_setv hL hR1 (writable n vVN (by decide) (by decide)) 0).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  set σ2 := (σ.setV vCT 0).setV vVN 0
  have hI0 : InnerInv n edge σ0 σ2 u 0 :=
    { ctx := (hI.ctx.setV vCT 0 (by simp [PVar]) (by decide) (by decide)).setV vVN 0
        (by simp [PVar]) (by decide) (by decide)
      UN := by simp [σ2, Function.update_of_ne (show vUN ≠ vVN by decide),
        Function.update_of_ne (show vUN ≠ vCT by decide), hI.UN]
      VN := by simp [σ2]
      U := by simp [σ2, Function.update_of_ne (show vU ≠ vVN by decide),
        Function.update_of_ne (show vU ≠ vCT by decide), hU]
      CT := by simp [σ2, Function.update_of_ne (show vCT ≠ vVN by decide), nbrsUpTo]
      nb := fun j hj => by simp [nbrsUpTo] at hj
      adj := fun v' hv' => absurd hv' (by omega)
      done := fun u' hu' => ((hI.done u' hu').setV vCT 0).setV vVN 0 }
  have := runs_forUpA hL vV vN (adjBody n)
    (fun j σ' acc => acc ≤ 3 + 48 * j ∧ InnerInv n edge σ0 σ' u j)
    (fun m' acc => acc ≤ 3 + 48 * n + 1 ∧ ∃ σ', Rel L σ' m' ∧ InnerInv n edge σ0 σ' u n)
    n (writable n vV (by decide) (by decide)) (nv_lt n vN (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2⟩ => ⟨h1, h2.setV_vV c⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨hacc, hI'⟩
      refine (runs_adjBody n edge σ0 σ' m' hR' u j hu hj hI' hjv).mono ?_
      rintro m'' k ⟨hk, σ'', hR'', hI'', hV''⟩
      exact ⟨σ'', hR'', hV'', by rw [hI''.ctx.N], by omega, hI''⟩)
    (fun σ' m' acc hR' _ _ ⟨hacc, hI'⟩ => ⟨by omega, σ', hR', hI'⟩)
    σ2 m2 2 hR2 (by simp [σ2, Function.update_of_ne (show vN ≠ vVN by decide),
      Function.update_of_ne (show vN ≠ vCT by decide), hI.ctx.N]) ⟨by omega, hI0⟩
  refine Runs.then this ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, hI3⟩
  refine (runs_seta hL hR3 (arr_lt n aDEG (by decide)) (nv_lt n vU (by decide))
    (nv_lt n vCT (by decide)) (by simp [L, hI3.U, hu])).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_seta hL hR4 (arr_lt n aROW (by decide)) (nv_lt n vU (by decide))
    (nv_lt n vUN (by decide)) (by simp [L, hI3.U, hu])).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine (runs_addv hL hR5 (writable n vUN (by decide) (by decide)) (nv_lt n vUN (by decide))
    (nv_lt n vN (by decide))).mono ?_
  rintro m6 _ ⟨rfl, hR6⟩
  set σ5 := (σ3.setA aDEG (σ3.v vU) (σ3.v vCT)).setA aROW (σ3.v vU) (σ3.v vUN)
  set σ6 := σ5.setV vUN (σ5.v vUN + σ5.v vN)
  have hA6 : ∀ A, A ≠ aDEG → A ≠ aROW → σ6.a A = σ3.a A := by
    intro A h1 h2; simp [σ6, σ5, Function.update_of_ne h1, Function.update_of_ne h2]
  have hDEG6 : σ6.a aDEG = Function.update (σ3.a aDEG) u (nbrs n edge u).length := by
    simp [σ6, σ5, hI3.U, hI3.CT, nbrs]
  have hROW6 : σ6.a aROW = Function.update (σ3.a aROW) u (u * n) := by
    simp [σ6, σ5, hI3.U, hI3.UN]
  refine ⟨by omega, σ6, hR6, ?_, by simp [σ6, σ5, hI3.U]⟩
  refine
    { ctx := ⟨((hI3.ctx.fr.setA aDEG _ _ (by simp [PArr])).setA aROW _ _ (by simp [PArr])).setV
          vUN _ (by simp [PVar]),
        by simp [σ6, σ5, hI3.ctx.N],
        ⟨by simp [σ6, σ5, hI3.ctx.C.c0], by simp [σ6, σ5, hI3.ctx.C.c2],
         by simp [σ6, σ5, hI3.ctx.C.c3], by simp [σ6, σ5, hI3.ctx.C.k0],
         by simp [σ6, σ5, hI3.ctx.C.ke]⟩,
        ⟨fun j hj => by rw [hA6 _ (by decide) (by decide)]; exact hI3.ctx.T.tin1 j hj,
         fun j hj => by rw [hA6 _ (by decide) (by decide)]; exact hI3.ctx.T.tin2 j hj,
         fun j hj => by rw [hA6 _ (by decide) (by decide)]; exact hI3.ctx.T.patch j hj⟩⟩
      UN := by simp [σ6, σ5, hI3.UN, hI3.ctx.N]; ring
      done := ?_ }
  intro u' hu'
  by_cases huu : u' = u
  · subst huu
    exact ⟨by rw [hROW6]; simp, by rw [hDEG6]; simp,
      fun j hj => by rw [hA6 _ (by decide) (by decide)]; exact hI3.nb j hj,
      fun v hv => by rw [hA6 _ (by decide) (by decide)]; exact hI3.adj v hv⟩
  · refine (hI3.done u' (by omega)).of_eq (by rw [hROW6, Function.update_of_ne huu])
      (by rw [hDEG6, Function.update_of_ne huu])
      (fun j _ => by rw [hA6 _ (by decide) (by decide)])
      (fun v _ => by rw [hA6 _ (by decide) (by decide)])

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

def adjPhase (n : ℕ) : Stmt :=
  let L := layout n
  L.setv vC0 0 ;; L.setv v2 2 ;; L.setv v3 3 ;; L.setv vK0c K0 ;; L.setv vKendc Kend ;;
  L.setv vUN 0 ;; L.forUpA vU vN (rowBody n)

theorem OuterInv.setV_vU {n : ℕ} {edge : Fin n → Fin n → Bool} {σ0 σ : AState} {u : ℕ}
    (h : OuterInv n edge σ0 σ u) (c : ℕ) : OuterInv n edge σ0 (σ.setV vU c) u :=
  ⟨h.ctx.setV vU c (by simp [PVar]) (by decide) (by decide),
    by simp [Function.update_of_ne (show vUN ≠ vU by decide), h.UN],
    fun u' hu' => (h.done u' hu').setV vU c⟩

theorem runs_adjPhase (n : ℕ) (edge : Fin n → Fin n → Bool) (σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (hN : σ.v vN = n) (hT : TblViews n edge σ) :
    Runs (adjPhase n) m (fun m' k => k ≤ 60 * (n + 1) ^ 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame PVar PArr σ σ' ∧ ∀ u < n, RowOK n edge σ' u) := by
  have hL := layout_wf n
  set L := layout n
  unfold adjPhase
  refine (runs_setv hL hR (writable n vC0 (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_setv hL hR1 (writable n v2 (by decide) (by decide)) 2).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_setv hL hR2 (writable n v3 (by decide) (by decide)) 3).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_setv hL hR3 (writable n vK0c (by decide) (by decide)) K0).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_setv hL hR4 (writable n vKendc (by decide) (by decide)) Kend).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine (runs_setv hL hR5 (writable n vUN (by decide) (by decide)) 0).then ?_
  rintro m6 _ ⟨rfl, hR6⟩
  set σ6 := (((((σ.setV vC0 0).setV v2 2).setV v3 3).setV vK0c K0).setV vKendc Kend).setV vUN 0
  have hO0 : OuterInv n edge σ σ6 0 :=
    { ctx := ⟨(((((Frame.of_setV vC0 0 (by simp [PVar])).setV v2 2 (by simp [PVar])).setV v3 3
          (by simp [PVar])).setV vK0c K0 (by simp [PVar])).setV vKendc Kend (by simp [PVar])).setV
          vUN 0 (by simp [PVar]),
        by simp [σ6, Function.update_apply, hN],
        ⟨by simp [σ6, Function.update_apply], by simp [σ6, Function.update_apply],
         by simp [σ6, Function.update_apply], by simp [σ6, Function.update_apply],
         by simp [σ6, Function.update_apply]⟩,
        ⟨hT.tin1, hT.tin2, hT.patch⟩⟩
      UN := by simp [σ6]
      done := fun u' hu' => absurd hu' (by omega) }
  have := runs_forUpA hL vU vN (rowBody n)
    (fun j σ' acc => acc ≤ 7 + (48 * n + 12) * j ∧ OuterInv n edge σ σ' j)
    (fun m' acc => acc ≤ 60 * (n + 1) ^ 2 ∧ ∃ σ', Rel L σ' m' ∧
      Frame PVar PArr σ σ' ∧ ∀ u < n, RowOK n edge σ' u)
    n (writable n vU (by decide) (by decide)) (nv_lt n vN (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2⟩ => ⟨h1, h2.setV_vU c⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨hacc, hI'⟩
      refine (runs_rowBody n edge σ σ' m' hR' j hj hI' hjv).mono ?_
      rintro m'' k ⟨hk, σ'', hR'', hI'', hU''⟩
      refine ⟨σ'', hR'', hU'', by rw [hI''.ctx.N], ?_, hI''⟩
      have : (48 * n + 12) * (j + 1) = (48 * n + 12) * j + 48 * n + 12 := by ring
      omega)
    (by
      intro σ' m' acc hR' _ _ ⟨hacc, hI'⟩
      refine ⟨?_, σ', hR', hI'.ctx.fr, hI'.done⟩
      have : (48 * n + 12) * n ≤ 48 * n * n + 12 * n := by ring_nf; omega
      nlinarith)
    σ6 m6 6 hR6 (by simp [σ6, Function.update_apply, hN]) ⟨by omega, hO0⟩
  refine this.mono ?_
  rintro m' k ⟨h1, h2⟩
  exact ⟨by omega, h2⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/DPMath.lean =====
section
/-!
Mathematics of the separator dynamic program for maximum-weight independent set.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped BigOperators

namespace WSL.DP

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) (wt : V → ℝ)

/-- `J` is a feasible partial solution inside `W` compatible with the boundary choice `I`. -/
def Feasible (W I J : Finset V) : Prop :=
  J ⊆ W ∧ G.IsIndepSet (J : Set V) ∧ ∀ x ∈ J, ∀ y ∈ I, ¬ G.Adj x y

/-- A correct table entry for region `W` and boundary choice `I`. -/
def EntryOK (W I : Finset V) (val : ℝ) (J : Finset V) : Prop :=
  Feasible G W I J ∧ val = ∑ v ∈ J, wt v ∧
    ∀ J', Feasible G W I J' → ∑ v ∈ J', wt v ≤ val

/-- Node invariant: the boundary is disjoint from the region and contains its neighbourhood. -/
def NodeOK (W S : Finset V) : Prop :=
  Disjoint S W ∧ ∀ u ∈ W, ∀ v, G.Adj u v → v ∈ W ∨ v ∈ S

/-- A valid split of the node `(W, S)`. -/
structure SplitOK (W S X WA SA WB SB : Finset V) : Prop where
  cover : W = X ∪ WA ∪ WB
  dXA : Disjoint X WA
  dXB : Disjoint X WB
  dAB : Disjoint WA WB
  sA : SA ⊆ S ∪ X
  sB : SB ⊆ S ∪ X
  nA : ∀ u ∈ WA, ∀ v, G.Adj u v → v ∈ WA ∨ v ∈ SA
  nB : ∀ u ∈ WB, ∀ v, G.Adj u v → v ∈ WB ∨ v ∈ SB

variable {G}

theorem SplitOK.nodeA {W S X WA SA WB SB : Finset V} (h : SplitOK G W S X WA SA WB SB)
    (hN : NodeOK G W S) : NodeOK G WA SA := by
  refine ⟨?_, h.nA⟩
  rw [Finset.disjoint_left]
  intro v hvS hvW
  rcases Finset.mem_union.1 (h.sA hvS) with hv | hv
  · exact Finset.disjoint_left.1 hN.1 hv (by rw [h.cover]; simp [hvW])
  · exact Finset.disjoint_left.1 h.dXA hv hvW

theorem SplitOK.nodeB {W S X WA SA WB SB : Finset V} (h : SplitOK G W S X WA SA WB SB)
    (hN : NodeOK G W S) : NodeOK G WB SB := by
  refine ⟨?_, h.nB⟩
  rw [Finset.disjoint_left]
  intro v hvS hvW
  rcases Finset.mem_union.1 (h.sB hvS) with hv | hv
  · exact Finset.disjoint_left.1 hN.1 hv (by rw [h.cover]; simp [hvW])
  · exact Finset.disjoint_left.1 h.dXB hv hvW

/-- The empty region: the only feasible set is empty. -/
theorem entry_empty (I : Finset V) : EntryOK G wt ∅ I 0 ∅ := by
  refine ⟨⟨by simp, by simp, by simp⟩, by simp, ?_⟩
  intro J' hJ'
  have : J' = ∅ := Finset.subset_empty.1 hJ'.1
  simp [this]

/-- Candidates of the combination step. -/
def Cand (G : SimpleGraph V) (I X JX : Finset V) : Prop :=
  JX ⊆ X ∧ G.IsIndepSet (JX : Set V) ∧ ∀ x ∈ JX, ∀ y ∈ I, ¬ G.Adj x y

/-- Soundness of a combined candidate. -/
theorem combine_feasible {W S X WA SA WB SB : Finset V} (h : SplitOK G W S X WA SA WB SB)
    (hN : NodeOK G W S) {I JX JA JB : Finset V} (hI : I ⊆ S) (hc : Cand G I X JX)
    (hA : Feasible G WA ((I ∪ JX) ∩ SA) JA) (hB : Feasible G WB ((I ∪ JX) ∩ SB) JB) :
    Feasible G W I (JX ∪ JA ∪ JB) := by
  obtain ⟨hJXs, hJXi, hJXI⟩ := hc
  obtain ⟨hJAs, hJAi, hJAI⟩ := hA
  obtain ⟨hJBs, hJBi, hJBI⟩ := hB
  have hWS : ∀ v ∈ W, v ∉ S := fun v hv hs => Finset.disjoint_left.1 hN.1 hs hv
  -- edges from a region vertex to outside land in its boundary
  have edgeA : ∀ a ∈ JA, ∀ y, G.Adj a y → y ∉ WA → y ∈ SA := by
    intro a ha y hy hyW
    rcases h.nA a (hJAs ha) y hy with h1 | h1
    · exact absurd h1 hyW
    · exact h1
  have edgeB : ∀ b ∈ JB, ∀ y, G.Adj b y → y ∉ WB → y ∈ SB := by
    intro b hb y hy hyW
    rcases h.nB b (hJBs hb) y hy with h1 | h1
    · exact absurd h1 hyW
    · exact h1
  have hXnA : ∀ x ∈ X, x ∉ WA := fun x hx hA => Finset.disjoint_left.1 h.dXA hx hA
  have hXnB : ∀ x ∈ X, x ∉ WB := fun x hx hB => Finset.disjoint_left.1 h.dXB hx hB
  have hSnA : ∀ y ∈ S, y ∉ WA := fun y hy hA => hWS y (by rw [h.cover]; simp [hA]) hy
  have hSnB : ∀ y ∈ S, y ∉ WB := fun y hy hB => hWS y (by rw [h.cover]; simp [hB]) hy
  have hBnA : ∀ y ∈ WB, y ∉ WA := fun y hy hA => Finset.disjoint_left.1 h.dAB hA hy
  have hBnSA : ∀ y ∈ WB, y ∉ SA := by
    intro y hy hs
    rcases Finset.mem_union.1 (h.sA hs) with h1 | h1
    · exact hSnB y h1 hy
    · exact hXnB y h1 hy
  -- adjacency between parts
  have nXA : ∀ x ∈ JX, ∀ a ∈ JA, ¬ G.Adj x a := by
    intro x hx a ha hxa
    have := edgeA a ha x hxa.symm (hXnA x (hJXs hx))
    exact hJAI a ha x (by simp [hx, this]) hxa.symm
  have nXB : ∀ x ∈ JX, ∀ b ∈ JB, ¬ G.Adj x b := by
    intro x hx b hb hxb
    have := edgeB b hb x hxb.symm (hXnB x (hJXs hx))
    exact hJBI b hb x (by simp [hx, this]) hxb.symm
  have nAB : ∀ a ∈ JA, ∀ b ∈ JB, ¬ G.Adj a b := by
    intro a ha b hb hab
    exact hBnSA b (hJBs hb) (edgeA a ha b hab (hBnA b (hJBs hb)))
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [h.cover]
    simp only [Finset.mem_union] at hv ⊢
    rcases hv with (hv | hv) | hv
    · exact Or.inl (Or.inl (hJXs hv))
    · exact Or.inl (Or.inr (hJAs hv))
    · exact Or.inr (hJBs hv)
  · intro u hu v hv huv hadj
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
    rcases hu with (hu | hu) | hu <;> rcases hv with (hv | hv) | hv
    · exact hJXi hu hv huv hadj
    · exact nXA u hu v hv hadj
    · exact nXB u hu v hv hadj
    · exact nXA v hv u hu hadj.symm
    · exact hJAi hu hv huv hadj
    · exact nAB u hu v hv hadj
    · exact nXB v hv u hu hadj.symm
    · exact nAB v hv u hu hadj.symm
    · exact hJBi hu hv huv hadj
  · intro x hx y hy hxy
    simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact hJXI x hx y hy hxy
    · have := edgeA x hx y hxy (hSnA y (hI hy))
      exact hJAI x hx y (by simp [hy, this]) hxy
    · have := edgeB x hx y hxy (hSnB y (hI hy))
      exact hJBI x hx y (by simp [hy, this]) hxy

/-- Decomposition of a feasible set along a split. -/
theorem feasible_decompose {W S X WA SA WB SB : Finset V} (h : SplitOK G W S X WA SA WB SB)
    {I J : Finset V} (hJ : Feasible G W I J) :
    Cand G I X (J ∩ X) ∧ Feasible G WA ((I ∪ J ∩ X) ∩ SA) (J ∩ WA) ∧
      Feasible G WB ((I ∪ J ∩ X) ∩ SB) (J ∩ WB) := by
  obtain ⟨hJs, hJi, hJI⟩ := hJ
  have hsub : ∀ T : Finset V, G.IsIndepSet ((J ∩ T : Finset V) : Set V) := by
    intro T
    exact hJi.mono (by intro v hv; simp at hv; exact hv.1)
  refine ⟨⟨Finset.inter_subset_right, hsub X, ?_⟩, ⟨Finset.inter_subset_right, hsub WA, ?_⟩,
    ⟨Finset.inter_subset_right, hsub WB, ?_⟩⟩
  · intro x hx y hy
    exact hJI x (Finset.mem_inter.1 hx).1 y hy
  · intro x hx y hy hxy
    simp only [Finset.mem_inter, Finset.mem_union] at hx hy
    rcases hy.1 with hy1 | hy1
    · exact hJI x hx.1 y hy1 hxy
    · exact hJi hx.1 hy1.1 (G.ne_of_adj hxy) hxy
  · intro x hx y hy hxy
    simp only [Finset.mem_inter, Finset.mem_union] at hx hy
    rcases hy.1 with hy1 | hy1
    · exact hJI x hx.1 y hy1 hxy
    · exact hJi hx.1 hy1.1 (G.ne_of_adj hxy) hxy

theorem sum_split {W S X WA SA WB SB : Finset V} (h : SplitOK G W S X WA SA WB SB)
    {J : Finset V} (hJ : J ⊆ W) :
    ∑ v ∈ J, wt v = ∑ v ∈ J ∩ X, wt v + ∑ v ∈ J ∩ WA, wt v + ∑ v ∈ J ∩ WB, wt v := by
  have e : J = (J ∩ X ∪ J ∩ WA) ∪ J ∩ WB := by
    ext v; constructor
    · intro hv
      have := hJ hv
      rw [h.cover] at this
      simp only [Finset.mem_union, Finset.mem_inter] at this ⊢
      tauto
    · intro hv; simp only [Finset.mem_union, Finset.mem_inter] at hv; tauto
  conv_lhs => rw [e]
  rw [Finset.sum_union, Finset.sum_union]
  · exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right h.dXA)
  · rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right h.dXB),
      Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right h.dAB)⟩

theorem sum_union3 {W S X WA SA WB SB : Finset V} (h : SplitOK G W S X WA SA WB SB)
    {JX JA JB : Finset V} (hX : JX ⊆ X) (hA : JA ⊆ WA) (hB : JB ⊆ WB) :
    ∑ v ∈ JX ∪ JA ∪ JB, wt v = ∑ v ∈ JX, wt v + ∑ v ∈ JA, wt v + ∑ v ∈ JB, wt v := by
  rw [Finset.sum_union, Finset.sum_union]
  · exact Finset.disjoint_of_subset_left hX (Finset.disjoint_of_subset_right hA h.dXA)
  · rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_of_subset_left hX (Finset.disjoint_of_subset_right hB h.dXB),
      Finset.disjoint_of_subset_left hA (Finset.disjoint_of_subset_right hB h.dAB)⟩

/-- The combination step: given correct child entries for every boundary choice, the best
candidate gives a correct entry for the parent. -/
theorem combine_entry {W S X WA SA WB SB : Finset V} (h : SplitOK G W S X WA SA WB SB)
    (hN : NodeOK G W S) {I : Finset V} (hI : I ⊆ S)
    (valA valB : Finset V → ℝ) (setA setB : Finset V → Finset V)
    (hA : ∀ T, T ⊆ SA → EntryOK G wt WA T (valA T) (setA T))
    (hB : ∀ T, T ⊆ SB → EntryOK G wt WB T (valB T) (setB T))
    (JX : Finset V) (hc : Cand G I X JX)
    (hbest : ∀ JX', Cand G I X JX' →
      ∑ v ∈ JX', wt v + valA ((I ∪ JX') ∩ SA) + valB ((I ∪ JX') ∩ SB) ≤
      ∑ v ∈ JX, wt v + valA ((I ∪ JX) ∩ SA) + valB ((I ∪ JX) ∩ SB)) :
    EntryOK G wt W I
      (∑ v ∈ JX, wt v + valA ((I ∪ JX) ∩ SA) + valB ((I ∪ JX) ∩ SB))
      (JX ∪ setA ((I ∪ JX) ∩ SA) ∪ setB ((I ∪ JX) ∩ SB)) := by
  have eA := hA ((I ∪ JX) ∩ SA) Finset.inter_subset_right
  have eB := hB ((I ∪ JX) ∩ SB) Finset.inter_subset_right
  refine ⟨combine_feasible h hN hI hc eA.1 eB.1, ?_, ?_⟩
  · rw [sum_union3 wt h hc.1 eA.1.1 eB.1.1, eA.2.1, eB.2.1]
  · intro J' hJ'
    obtain ⟨hcX, hfA, hfB⟩ := feasible_decompose h hJ'
    rw [sum_split wt h hJ'.1]
    have h1 := (hA _ Finset.inter_subset_right).2.2 _ hfA
    have h2 := (hB _ Finset.inter_subset_right).2.2 _ hfB
    have h3 := hbest _ hcX
    linarith

end WSL.DP
end

-- ===== from Solutions/WS/TreeDefs.lean =====
section
/-! # Data of the separator tree -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

abbrev vNC : ℕ := 79
abbrev vNI : ℕ := 80
abbrev vHP : ℕ := 81
abbrev vRHP : ℕ := 82
abbrev vWL : ℕ := 83

/-- The list stored in the heap at `[b, b+len)`. -/
def heapList (σ : AState) (b len : ℕ) : List ℕ := (List.range len).map (fun k => σ.h (b + k))

/-- Vertices named by a list of numbers. -/
def toFin (n : ℕ) (l : List ℕ) : Finset (Fin n) := Finset.univ.filter (fun v => v.val ∈ l)

/-- A well-formed vertex list: no duplicates, all entries `< n`. -/
def VList (n : ℕ) (l : List ℕ) : Prop := l.Nodup ∧ ∀ x ∈ l, x < n

def Slist (σ : AState) (j : ℕ) : List ℕ := heapList σ (σ.a aNSB j) (σ.a aNSL j)
def Xlist (σ : AState) (j : ℕ) : List ℕ := heapList σ (σ.a aNXB j) (σ.a aNXL j)

/-- The input graph, as a simple graph on `Fin n`. -/
def theG (n : ℕ) (edge : Fin n → Fin n → Bool) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel (fun u v => edge u v = true)

theorem theG_adj (n : ℕ) (edge : Fin n → Fin n → Bool) (u v : Fin n) :
    (theG n edge).Adj u v ↔ adjN n edge u.val v.val := by
  simp only [theG, SimpleGraph.fromRel_adj, adjN, ne_eq, Fin.val_inj]
  rw [tbl_entry, tbl_entry]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | h2 <;> simp [h2]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | h2
    · left; by_contra h; simp [h] at h2
    · right; by_contra h; simp [h] at h2

/-- The region owned by node `j`. -/
def ownSet (n : ℕ) (σ : AState) (j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => σ.a aOWN v.val = j)

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

abbrev vZ : ℕ := 84
abbrev vJ2 : ℕ := 85
abbrev aPOW2 : ℕ := 21

/-- Arrays that no tree-phase procedure may modify. -/
def TProt (A : ℕ) : Prop := A = aADJ ∨ A = aROW ∨ A = aDEG ∨ A = aNB ∨ A = aPOW2

/-- Node arrays. -/
def NodeArr (A : ℕ) : Prop :=
  A = aNSB ∨ A = aNSL ∨ A = aNXB ∨ A = aNXL ∨ A = aNCA ∨ A = aNCB

/-- Variables that no tree-phase procedure may modify (except the tree driver). -/
def TPVar (x : ℕ) : Prop := x = vN ∨ x = vW ∨ x = vNNL ∨ x = vZ ∨ x = vNI

/-- The heap stores the list `[b, b+len)` below `hp`. -/
def Below (b len hp : ℕ) : Prop := b + len ≤ hp

variable (n : ℕ) (edge : Fin n → Fin n → Bool)

/-- What a split of node `i` (next free id `c`) achieves. `Bnd` is a side hypothesis under which
the sizes stay small. -/
structure SplitPost (Bnd : Prop) (β wx : ℕ) (σ σ' : AState) (i c : ℕ) : Prop where
  nca : σ'.a aNCA i = c
  ncb : σ'.a aNCB i = c + 1
  nc : σ'.v vNC = c + 2
  tp : ∀ x, TPVar x → σ'.v x = σ.v x
  hp : σ.v vHP ≤ σ'.v vHP
  heap : ∀ j < σ.v vHP, σ'.h j = σ.h j
  prot : ∀ A, TProt A → σ'.a A = σ.a A
  nsb : ∀ j, j ≠ c → j ≠ c + 1 → σ'.a aNSB j = σ.a aNSB j
  nsl : ∀ j, j ≠ c → j ≠ c + 1 → σ'.a aNSL j = σ.a aNSL j
  nxb : ∀ j, j ≠ i → σ'.a aNXB j = σ.a aNXB j
  nxl : ∀ j, j ≠ i → σ'.a aNXL j = σ.a aNXL j
  nca' : ∀ j, j ≠ i → σ'.a aNCA j = σ.a aNCA j
  ncb' : ∀ j, j ≠ i → σ'.a aNCB j = σ.a aNCB j
  belowX : Below (σ'.a aNXB i) (σ'.a aNXL i) (σ'.v vHP)
  belowA : Below (σ'.a aNSB c) (σ'.a aNSL c) (σ'.v vHP)
  belowB : Below (σ'.a aNSB (c + 1)) (σ'.a aNSL (c + 1)) (σ'.v vHP)
  vX : VList n (Xlist σ' i)
  vA : VList n (Slist σ' c)
  vB : VList n (Slist σ' (c + 1))
  own_keep : ∀ v < n, σ.a aOWN v ≠ i → σ'.a aOWN v = σ.a aOWN v
  own_new : ∀ v < n, σ.a aOWN v = i → σ'.a aOWN v = i ∨ σ'.a aOWN v = c ∨ σ'.a aOWN v = c + 1
  X_def : toFin n (Xlist σ' i) = (ownSet n σ i).filter (fun v => σ'.a aOWN v.val = i)
  X_ne : Xlist σ' i ≠ []
  split : DP.SplitOK (theG n edge) (ownSet n σ i) (toFin n (Slist σ i)) (toFin n (Xlist σ' i))
    (ownSet n σ' c) (toFin n (Slist σ' c)) (ownSet n σ' (c + 1)) (toFin n (Slist σ' (c + 1)))
  small : Bnd → (Slist σ i).length ≤ β →
    (Slist σ' c).length ≤ β ∧ (Slist σ' (c + 1)).length ≤ β ∧ (Xlist σ' i).length ≤ wx
  ra : σ'.ra = σ.ra
  rh : σ'.rh = σ.rh

end Solver
end WSL
end

-- ===== from Solutions/WS/TreeBuild.lean =====
section
/-! # The tree driver: process nodes in creation order. -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

variable (n : ℕ) (edge : Fin n → Fin n → Bool)

/-- A processed node: a leaf or a valid split into its two children. -/
def NodeDone (σ : AState) (Wg : ℕ → Finset (Fin n)) (Bnd : Prop) (wx : ℕ) (j : ℕ) : Prop :=
  (Wg j = ∅ ∧ σ.a aNXL j = 0 ∧ σ.a aNCA j = 0) ∨
  (∃ c, σ.a aNCA j = c ∧ σ.a aNCB j = c + 1 ∧ j < c ∧ c + 1 < σ.v vNC ∧
    VList n (Xlist σ j) ∧ Below (σ.a aNXB j) (σ.a aNXL j) (σ.v vHP) ∧ Xlist σ j ≠ [] ∧
    DP.SplitOK (theG n edge) (Wg j) (toFin n (Slist σ j)) (toFin n (Xlist σ j))
      (Wg c) (toFin n (Slist σ c)) (Wg (c + 1)) (toFin n (Slist σ (c + 1))) ∧
    (Bnd → (Xlist σ j).length ≤ wx))

/-- Count of vertices still owned by unprocessed nodes. -/
def openCount (σ : AState) : ℕ :=
  (Finset.univ.filter (fun v : Fin n => σ.v vNI ≤ σ.a aOWN v.val)).card

structure TreeInv (Bnd : Prop) (β wx : ℕ) (σ0 σ : AState) (Wg : ℕ → Finset (Fin n)) : Prop where
  ni_le : σ.v vNI ≤ σ.v vNC
  nc_pos : 0 < σ.v vNC
  bound : σ.v vNC + 2 * openCount n σ ≤ 2 * n + 1
  own_lt : ∀ v < n, σ.a aOWN v < σ.v vNC
  open_W : ∀ j, σ.v vNI ≤ j → j < σ.v vNC → Wg j = ownSet n σ j
  done : ∀ j < σ.v vNI, NodeDone n edge σ Wg Bnd wx j
  node : ∀ j < σ.v vNC, DP.NodeOK (theG n edge) (Wg j) (toFin n (Slist σ j)) ∧
    VList n (Slist σ j) ∧ Below (σ.a aNSB j) (σ.a aNSL j) (σ.v vHP)
  root : Wg 0 = Finset.univ ∧ σ.a aNSL 0 = 0
  sizes : Bnd → ∀ j < σ.v vNC, (Slist σ j).length ≤ β
  tp : ∀ x, TPVar x → x ≠ vNI → σ.v x = σ0.v x
  prot : ∀ A, TProt A → σ.a A = σ0.a A
  ra : σ.ra = σ0.ra
  rh : σ.rh = σ0.rh
  z : σ.v vZ = 0

/-- Slist/Xlist only depend on the heap below `hp` and on the node arrays. -/
theorem heapList_congr (σ σ' : AState) (b len : ℕ) (h : ∀ k < len, σ'.h (b + k) = σ.h (b + k)) :
    heapList σ' b len = heapList σ b len := by
  unfold heapList
  apply List.map_congr_left
  intro k hk
  exact h k (List.mem_range.1 hk)

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

def leafStmt (n : ℕ) : Stmt :=
  (layout n).seta aNXL vNI vZ ;; (layout n).seta aNCA vNI vZ ;; (layout n).seta aNCB vNI vZ

def countStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.setv vWL 0 ;;
  L.forUpA vJ2 vN (L.geta vT aOWN vJ2 ;;
    .ite (L.cLe vT vNI) (.ite (L.cLe vNI vT) (L.incv vWL) .skip) .skip)

def procNode (n : ℕ) (split : Stmt) : Stmt :=
  countStmt n ;; .ite ((layout n).cGt vWL vZ) split (leafStmt n) ;; (layout n).incv vNI

variable (n : ℕ) (edge : Fin n → Fin n → Bool)

/-- Specification of a split procedure. `PF` describes the protected data it may rely on. -/
def SplitSpec (PF : AState → Prop) (Bnd : Prop) (β wx : ℕ) (split : Stmt) (cb : ℕ → ℕ) : Prop :=
  ∀ σ m i c, Rel (layout n) σ m → PF σ → σ.v vNI = i → σ.v vNC = c → c + 2 ≤ 2 * n + 1 →
    i < c → (ownSet n σ i).Nonempty → (∀ v < n, σ.a aOWN v < c) →
    DP.NodeOK (theG n edge) (ownSet n σ i) (toFin n (Slist σ i)) → VList n (Slist σ i) →
    Below (σ.a aNSB i) (σ.a aNSL i) (σ.v vHP) → σ.v vZ = 0 → σ.v vN = n →
    Runs split m (fun m' k => (Bnd → k ≤ cb (Slist σ i).length) ∧ ∃ σ', Rel (layout n) σ' m' ∧
      SplitPost n edge Bnd β wx σ σ' i c)

theorem ownSet_card_le (σ : AState) (i : ℕ) (hi : σ.v vNI = i) :
    (ownSet n σ i).card ≤ openCount n σ := by
  apply Finset.card_le_card
  intro v hv
  simp only [ownSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  simp only [openCount, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- The counting loop: `vWL := |ownSet i|`. Only scratch variables change. -/
theorem runs_count (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hN : σ.v vN = n) :
    Runs (countStmt n) m (fun m' k => k ≤ 10 * n + 3 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v vWL = (ownSet n σ (σ.v vNI)).card ∧
      (∀ x, x ≠ vWL → x ≠ vT → x ≠ vJ2 → σ'.v x = σ.v x) ∧
      σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  set L := layout n
  unfold countStmt
  refine (runs_setv hL hR (writable n vWL (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  set i := σ.v vNI
  have := runs_forUpA hL vJ2 vN (L.geta vT aOWN vJ2 ;;
      .ite (L.cLe vT vNI) (.ite (L.cLe vNI vT) (L.incv vWL) .skip) .skip)
    (fun j σ' acc => acc ≤ 2 + 10 * j ∧
      σ'.v vWL = (Finset.univ.filter (fun v : Fin n => v.val < j ∧ σ.a aOWN v.val = i)).card ∧
      (∀ x, x ≠ vWL → x ≠ vT → x ≠ vJ2 → σ'.v x = σ.v x) ∧
      σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    (fun m' acc => acc ≤ 10 * n + 3 ∧ ∃ σ', Rel L σ' m' ∧
      σ'.v vWL = (ownSet n σ i).card ∧
      (∀ x, x ≠ vWL → x ≠ vT → x ≠ vJ2 → σ'.v x = σ.v x) ∧
      σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    n (writable n vJ2 (by decide) (by decide)) (nv_lt n vN (by decide)) (by decide)
    (by
      intro j σ' acc c ⟨h1, h2, h3, h4⟩
      refine ⟨h1, by simp [Function.update_of_ne (show vWL ≠ vJ2 by decide), h2], ?_, h4⟩
      intro x a1 a2 a3
      simp [Function.update_of_ne a3, h3 x a1 a2 a3])
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨hacc, hWL, hfr, ha, hh, hr, hra, hrh⟩
      refine (runs_geta hL hR' (writable n vT (by decide) (by decide)) (arr_lt n aOWN (by decide))
        (nv_lt n vJ2 (by decide)) (by
          simp [L, layout, asize, hsize, NA, hjv, aOWN]; omega)).then ?_
      rintro m1 _ ⟨rfl, hR1'⟩
      set σ1 := σ'.setV vT (σ'.a aOWN (σ'.v vJ2))
      have hT1 : σ1.v vT = σ.a aOWN j := by simp [σ1, hjv, ha]
      have hNI1 : σ1.v vNI = i := by
        simp [σ1, hfr vNI (by decide) (by decide) (by decide), i]
      have hset : ∀ b : Prop, [Decidable b] →
          (Finset.univ.filter (fun v : Fin n => v.val < j + 1 ∧ σ.a aOWN v.val = i)).card =
          (Finset.univ.filter (fun v : Fin n => v.val < j ∧ σ.a aOWN v.val = i)).card +
            (if σ.a aOWN j = i then 1 else 0) := by
        intro _ _
        have e : Finset.univ.filter (fun v : Fin n => v.val < j + 1 ∧ σ.a aOWN v.val = i) =
            Finset.univ.filter (fun v : Fin n => v.val < j ∧ σ.a aOWN v.val = i) ∪
            (if σ.a aOWN j = i then {⟨j, hj⟩} else ∅) := by
          ext v
          by_cases hv : v.val = j
          · have : v = ⟨j, hj⟩ := Fin.ext hv
            subst this
            split_ifs with h <;> simp [h]
          · split_ifs with h
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_singleton]
              constructor
              · rintro ⟨h1, h2⟩; left; exact ⟨by omega, h2⟩
              · rintro (⟨h1, h2⟩ | h1)
                · exact ⟨by omega, h2⟩
                · exact absurd (congrArg Fin.val h1) hv
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.union_empty]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
              · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
        rw [e]
        split_ifs with h
        · rw [Finset.card_union_of_disjoint]
          · simp
          · rw [Finset.disjoint_singleton_right]
            simp
        · simp
      have hfr1 : ∀ x, x ≠ vWL → x ≠ vT → x ≠ vJ2 → σ1.v x = σ.v x := by
        intro x a1 a2 a3; simp [σ1, Function.update_of_ne a2, hfr x a1 a2 a3]
      apply Runs.ite
      · intro hc1
        rw [cLe_eval hL hR1' (nv_lt n vT (by decide)) (nv_lt n vNI (by decide)), hT1, hNI1] at hc1
        apply Runs.ite
        · intro hc2
          rw [cLe_eval hL hR1' (nv_lt n vNI (by decide)) (nv_lt n vT (by decide)), hT1,
            hNI1] at hc2
          refine (runs_incv hL hR1' (writable n vWL (by decide) (by decide))).mono ?_
          rintro m2 _ ⟨rfl, hR2⟩
          refine ⟨_, hR2, by simp [σ1, hjv], by simp [σ1, hNv], by omega, ?_, ?_, ?_⟩
          · simp only [AState.setV_v, Function.update_self]
            rw [hset True, if_pos (by omega)]
            simp [σ1, hWL]
          · intro x a1 a2 a3
            simp [Function.update_of_ne a1, hfr1 x a1 a2 a3]
          · simp [σ1, ha, hh, hr, hra, hrh]
        · intro hc2
          rw [cLe_eval hL hR1' (nv_lt n vNI (by decide)) (nv_lt n vT (by decide)), hT1,
            hNI1] at hc2
          refine Runs.skip ?_
          refine ⟨_, hR1', by simp [σ1, hjv], by simp [σ1, hNv], by omega, ?_, hfr1, ?_⟩
          · rw [hset True, if_neg (by omega)]
            simp [σ1, hWL]
          · simp [σ1, ha, hh, hr, hra, hrh]
      · intro hc1
        rw [cLe_eval hL hR1' (nv_lt n vT (by decide)) (nv_lt n vNI (by decide)), hT1, hNI1] at hc1
        refine Runs.skip ?_
        refine ⟨_, hR1', by simp [σ1, hjv], by simp [σ1, hNv], by omega, ?_, hfr1, ?_⟩
        · rw [hset True, if_neg (by omega)]
          simp [σ1, hWL]
        · simp [σ1, ha, hh, hr, hra, hrh])
    (by
      intro σ' m' acc hR' _ _ ⟨hacc, hWL, hfr, ha⟩
      refine ⟨by omega, σ', hR', ?_, hfr, ha⟩
      rw [hWL]
      congr 1
      ext v
      simp [ownSet, v.isLt])
    _ m1 1 hR1 (by simp [hN]) ⟨by omega, by simp, fun x a1 _ _ => by
      simp [Function.update_of_ne a1], rfl, rfl, rfl, rfl, rfl⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem slist_eq (σ σ' : AState) (j hp : ℕ) (hb : σ'.a aNSB j = σ.a aNSB j)
    (hl : σ'.a aNSL j = σ.a aNSL j) (hheap : ∀ x < hp, σ'.h x = σ.h x)
    (hbel : Below (σ.a aNSB j) (σ.a aNSL j) hp) : Slist σ' j = Slist σ j := by
  unfold Slist; rw [hb, hl]
  exact heapList_congr σ σ' _ _ (fun k hk => hheap _ (by unfold Below at hbel; omega))

theorem xlist_eq (σ σ' : AState) (j hp : ℕ) (hb : σ'.a aNXB j = σ.a aNXB j)
    (hl : σ'.a aNXL j = σ.a aNXL j) (hheap : ∀ x < hp, σ'.h x = σ.h x)
    (hbel : Below (σ.a aNXB j) (σ.a aNXL j) hp) : Xlist σ' j = Xlist σ j := by
  unfold Xlist; rw [hb, hl]
  exact heapList_congr σ σ' _ _ (fun k hk => hheap _ (by unfold Below at hbel; omega))

theorem toFin_ne_empty (n : ℕ) (l : List ℕ) (hl : VList n l) (hne : l ≠ []) :
    (toFin n l).Nonempty := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
  exact ⟨⟨x, hl.2 x hx⟩, by simp [toFin, hx]⟩

/-- The tree-loop variant. -/
def treeMeasure (n : ℕ) (σ : AState) : ℕ := 2 * openCount n σ + (σ.v vNC - σ.v vNI)

/-- `TreeInv` does not mention scratch variables. -/
theorem TreeInv.scratch {n : ℕ} {edge : Fin n → Fin n → Bool} {Bnd : Prop} {β wx : ℕ}
    {σ0 σ σ' : AState} {Wg : ℕ → Finset (Fin n)} (h : TreeInv n edge Bnd β wx σ0 σ Wg)
    (hv : ∀ x, x = vNI ∨ x = vNC ∨ x = vHP ∨ TPVar x → σ'.v x = σ.v x)
    (ha : σ'.a = σ.a) (hh : σ'.h = σ.h) (hra : σ'.ra = σ.ra) (hrh : σ'.rh = σ.rh) :
    TreeInv n edge Bnd β wx σ0 σ' Wg := by
  have eNI := hv vNI (Or.inl rfl)
  have eNC := hv vNC (Or.inr (Or.inl rfl))
  have eHP := hv vHP (Or.inr (Or.inr (Or.inl rfl)))
  have hS : ∀ j, Slist σ' j = Slist σ j := fun j => by unfold Slist heapList; rw [ha, hh]
  have hX : ∀ j, Xlist σ' j = Xlist σ j := fun j => by unfold Xlist heapList; rw [ha, hh]
  have hown : ∀ j, ownSet n σ' j = ownSet n σ j := fun j => by unfold ownSet; rw [ha]
  have hoc : openCount n σ' = openCount n σ := by unfold openCount; rw [ha, eNI]
  refine
    { ni_le := by rw [eNI, eNC]; exact h.ni_le
      nc_pos := by rw [eNC]; exact h.nc_pos
      bound := by rw [eNC, hoc]; exact h.bound
      own_lt := fun v hv' => by rw [ha, eNC]; exact h.own_lt v hv'
      open_W := fun j h1 h2 => by rw [hown]; exact h.open_W j (eNI ▸ h1) (eNC ▸ h2)
      done := fun j hj => ?_
      node := fun j hj => by
        rw [hS, ha, eHP]; exact h.node j (eNC ▸ hj)
      root := by rw [ha]; exact h.root
      sizes := fun hB j hj => by rw [hS]; exact h.sizes hB j (eNC ▸ hj)
      tp := fun x hx hx' => by rw [hv x (Or.inr (Or.inr (Or.inr hx)))]; exact h.tp x hx hx'
      prot := fun A hA => by rw [ha]; exact h.prot A hA
      ra := by rw [hra]; exact h.ra
      rh := by rw [hrh]; exact h.rh
      z := by rw [hv vZ (Or.inr (Or.inr (Or.inr (by simp [TPVar]))))]; exact h.z }
  rcases h.done j (eNI ▸ hj) with hl | ⟨c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · left; rw [ha]; exact hl
  · right
    refine ⟨c, by rw [ha]; exact h1, by rw [ha]; exact h2, h3, by rw [eNC]; exact h4,
      by rw [hX]; exact h5, by rw [ha, eHP]; exact h6, by rw [hX]; exact h7, ?_, by rw [hX]; exact h9⟩
    rw [hX, hS, hS, hS]; exact h8

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

variable (n : ℕ) (edge : Fin n → Fin n → Bool)

/-- After a split the open count drops by the size of `X`. -/
theorem openCount_split (σ σ' : AState) (i c : ℕ) (hNI : σ.v vNI = i) (hic : i < c)
    (hkeep : ∀ v < n, σ.a aOWN v ≠ i → σ'.a aOWN v = σ.a aOWN v)
    (hnew : ∀ v < n, σ.a aOWN v = i → σ'.a aOWN v = i ∨ σ'.a aOWN v = c ∨ σ'.a aOWN v = c + 1) :
    (Finset.univ.filter (fun v : Fin n => i + 1 ≤ σ'.a aOWN v.val)).card +
      ((ownSet n σ i).filter (fun v => σ'.a aOWN v.val = i)).card = openCount n σ := by
  unfold openCount
  rw [hNI, ← Finset.card_union_of_disjoint]
  · congr 1
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, ownSet]
    by_cases hv : σ.a aOWN v.val = i
    · rcases hnew v.val v.isLt hv with h | h | h <;> rw [h] <;> simp [hv] <;> omega
    · rw [hkeep v.val v.isLt hv]; simp [hv]; omega
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ownSet] at h1 h2
    omega

theorem ownSet_split_keep (σ σ' : AState) (i c j : ℕ) (hji : j ≠ i) (hjc : j ≠ c)
    (hjc1 : j ≠ c + 1) (hkeep : ∀ v < n, σ.a aOWN v ≠ i → σ'.a aOWN v = σ.a aOWN v)
    (hnew : ∀ v < n, σ.a aOWN v = i → σ'.a aOWN v = i ∨ σ'.a aOWN v = c ∨ σ'.a aOWN v = c + 1) :
    ownSet n σ' j = ownSet n σ j := by
  ext v
  simp only [ownSet, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hv : σ.a aOWN v.val = i
  · rcases hnew v.val v.isLt hv with h | h | h <;> rw [h, hv] <;> omega
  · rw [hkeep v.val v.isLt hv]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

variable (n : ℕ) (edge : Fin n → Fin n → Bool)

/-- Tree invariant after a successful split of node `i` and advancing `vNI`. -/
theorem treeInv_after_split {PF : AState → Prop} {Bnd : Prop} {β wx : ℕ}
    (σ0 σ σ' : AState) (Wg : ℕ → Finset (Fin n)) (i c : ℕ)
    (hT : TreeInv n edge Bnd β wx σ0 σ Wg) (hNI : σ.v vNI = i) (hNC : σ.v vNC = c) (hic : i < c)
    (hP : SplitPost n edge Bnd β wx σ σ' i c) :
    TreeInv n edge Bnd β wx σ0 (σ'.setV vNI (i + 1))
      (fun j => if j = c then ownSet n σ' c else if j = c + 1 then ownSet n σ' (c + 1) else Wg j) := by
  set σ3 := σ'.setV vNI (i + 1)
  set Wg' := fun j => if j = c then ownSet n σ' c else if j = c + 1 then ownSet n σ' (c + 1)
    else Wg j
  have hHP : σ.v vHP ≤ σ'.v vHP := hP.hp
  have e3a : σ3.a = σ'.a := rfl
  have e3h : σ3.h = σ'.h := rfl
  have e3NC : σ3.v vNC = c + 2 := by simp [σ3, hP.nc]
  have e3HP : σ3.v vHP = σ'.v vHP := by simp [σ3]
  have e3NI : σ3.v vNI = i + 1 := by simp [σ3]
  have hS3 : ∀ j, Slist σ3 j = Slist σ' j := fun j => rfl
  have hX3 : ∀ j, Xlist σ3 j = Xlist σ' j := fun j => rfl
  have hown3 : ∀ j, ownSet n σ3 j = ownSet n σ' j := fun j => rfl
  have hSold : ∀ j < c, Slist σ' j = Slist σ j := fun j hj =>
    slist_eq σ σ' j (σ.v vHP) (hP.nsb j (by omega) (by omega)) (hP.nsl j (by omega) (by omega))
      hP.heap (hT.node j (hNC ▸ hj)).2.2
  have hWg' : ∀ j < c, Wg' j = Wg j := fun j hj => by
    simp [Wg', show j ≠ c by omega, show j ≠ c + 1 by omega]
  have hWgc : Wg' c = ownSet n σ' c := by simp [Wg']
  have hWgc1 : Wg' (c + 1) = ownSet n σ' (c + 1) := by simp [Wg']
  have hWi : Wg i = ownSet n σ i := hT.open_W i (by omega) (by omega)
  have hXne := toFin_ne_empty n _ hP.vX hP.X_ne
  have hoc := openCount_split n σ σ' i c hNI hic hP.own_keep hP.own_new
  have hoc3 : openCount n σ3 =
      (Finset.univ.filter (fun v : Fin n => i + 1 ≤ σ'.a aOWN v.val)).card := by
    unfold openCount; rw [e3NI]; rfl
  have hXcard : 1 ≤ ((ownSet n σ i).filter (fun v => σ'.a aOWN v.val = i)).card := by
    rw [← hP.X_def]; exact Finset.card_pos.2 hXne
  refine
    { ni_le := by rw [e3NI, e3NC]; omega
      nc_pos := by rw [e3NC]; have := hT.nc_pos; omega
      bound := by
        rw [e3NC, hoc3]
        have := hT.bound
        rw [hNC] at this
        omega
      own_lt := fun v hv => by
        rw [e3a, e3NC]
        by_cases h : σ.a aOWN v = i
        · rcases hP.own_new v hv h with h' | h' | h' <;> omega
        · rw [hP.own_keep v hv h]; have := hT.own_lt v hv; omega
      open_W := ?_
      done := ?_
      node := ?_
      root := ?_
      sizes := ?_
      tp := fun x hx hx' => by
        simp only [σ3, AState.setV_v]
        rw [Function.update_of_ne hx', hP.tp x hx]; exact hT.tp x hx hx'
      prot := fun A hA => by rw [e3a, hP.prot A hA]; exact hT.prot A hA
      ra := by simp [σ3, hP.ra, hT.ra]
      rh := by simp [σ3, hP.rh, hT.rh]
      z := by
        simp only [σ3, AState.setV_v]
        rw [Function.update_of_ne (by decide), hP.tp vZ (by simp [TPVar])]; exact hT.z }
  · -- open nodes
    intro j h1 h2
    rw [e3NI] at h1; rw [e3NC] at h2
    rw [hown3]
    by_cases hjc : j = c
    · subst hjc; exact hWgc
    by_cases hjc1 : j = c + 1
    · subst hjc1; exact hWgc1
    rw [hWg' j (by omega), hT.open_W j (by omega) (by omega),
      ownSet_split_keep n σ σ' i c j (by omega) hjc hjc1 hP.own_keep hP.own_new]
  · -- processed nodes
    intro j hj
    rw [e3NI] at hj
    by_cases hji : j = i
    · subst hji
      right
      refine ⟨c, hP.nca, hP.ncb, hic, by rw [e3NC]; omega, hP.vX, by rw [e3HP]; exact hP.belowX,
        hP.X_ne, ?_, ?_⟩
      · rw [hWg' j hic, hWgc, hWgc1, hS3, hS3, hS3, hX3, hSold j hic, hWi]
        exact hP.split
      · intro hB
        exact (hP.small hB (hT.sizes hB j (by omega))).2.2
    · have hjlt : j < i := by omega
      rcases hT.done j (by omega) with ⟨h1, h2, h3⟩ | ⟨c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      · left
        refine ⟨by rw [hWg' j (by omega)]; exact h1, ?_, ?_⟩
        · rw [e3a, hP.nxl j hji]; exact h2
        · rw [e3a, hP.nca' j hji]; exact h3
      · right
        have hc' : c' + 1 < c := by rw [hNC] at h4; exact h4
        have hXj : Xlist σ3 j = Xlist σ j := by
          rw [hX3]; exact xlist_eq σ σ' j (σ.v vHP) (hP.nxb j hji) (hP.nxl j hji) hP.heap h6
        refine ⟨c', by rw [e3a, hP.nca' j hji]; exact h1, by rw [e3a, hP.ncb' j hji]; exact h2,
          h3, by rw [e3NC]; omega, by rw [hXj]; exact h5, ?_, by rw [hXj]; exact h7, ?_,
          by rw [hXj]; exact h9⟩
        · rw [e3a, e3HP, hP.nxb j hji, hP.nxl j hji]; unfold Below at h6 ⊢; omega
        · rw [hWg' j (by omega), hWg' c' (by omega), hWg' (c' + 1) hc', hXj, hS3, hS3, hS3,
            hSold j (by omega), hSold c' (by omega), hSold (c' + 1) hc']
          exact h8
  · -- node facts
    intro j hj
    rw [e3NC] at hj
    rw [hS3, e3a, e3HP]
    by_cases hjc : j = c
    · subst hjc
      refine ⟨by rw [hWgc]; exact hP.split.nodeA (by rw [← hWi]; exact (hT.node i (by omega)).1),
        hP.vA, hP.belowA⟩
    by_cases hjc1 : j = c + 1
    · subst hjc1
      refine ⟨by rw [hWgc1]; exact hP.split.nodeB (by rw [← hWi]; exact (hT.node i (by omega)).1),
        hP.vB, hP.belowB⟩
    have hjlt : j < c := by omega
    obtain ⟨n1, n2, n3⟩ := hT.node j (by omega)
    refine ⟨by rw [hWg' j hjlt, hSold j hjlt]; exact n1, by rw [hSold j hjlt]; exact n2, ?_⟩
    rw [hP.nsb j hjc hjc1, hP.nsl j hjc hjc1]; unfold Below at n3 ⊢; omega
  · -- root
    refine ⟨by rw [hWg' 0 (by omega)]; exact hT.root.1, ?_⟩
    rw [e3a, hP.nsl 0 (by omega) (by omega)]; exact hT.root.2
  · -- sizes
    intro hB j hj
    rw [e3NC] at hj
    rw [hS3]
    by_cases hjc : j = c
    · subst hjc; exact (hP.small hB (hT.sizes hB i (by omega))).1
    by_cases hjc1 : j = c + 1
    · subst hjc1; exact (hP.small hB (hT.sizes hB i (by omega))).2.1
    rw [hSold j (by omega)]; exact hT.sizes hB j (by omega)

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

variable (n : ℕ) (edge : Fin n → Fin n → Bool)

theorem treeInv_after_leaf {Bnd : Prop} {β wx : ℕ}
    (σ0 σ : AState) (Wg : ℕ → Finset (Fin n)) (i : ℕ)
    (hT : TreeInv n edge Bnd β wx σ0 σ Wg) (hNI : σ.v vNI = i) (hlt : i < σ.v vNC)
    (hemp : ownSet n σ i = ∅) :
    TreeInv n edge Bnd β wx σ0
      ((((σ.setA aNXL i 0).setA aNCA i 0).setA aNCB i 0).setV vNI (i + 1)) Wg := by
  set σ' := (((σ.setA aNXL i 0).setA aNCA i 0).setA aNCB i 0).setV vNI (i + 1)
  have eNI : σ'.v vNI = i + 1 := by simp [σ']
  have ev : ∀ x, x ≠ vNI → σ'.v x = σ.v x := fun x hx => by
    simp [σ', Function.update_of_ne hx]
  have eA : ∀ A, A ≠ aNXL → A ≠ aNCA → A ≠ aNCB → σ'.a A = σ.a A := fun A h1 h2 h3 => by
    simp [σ', Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  have eh : σ'.h = σ.h := rfl
  have hS : ∀ j, Slist σ' j = Slist σ j := fun j => by
    unfold Slist heapList; rw [eA _ (by decide) (by decide) (by decide),
      eA aNSL (by decide) (by decide) (by decide), eh]
  have hown : ∀ j, ownSet n σ' j = ownSet n σ j := fun j => by
    unfold ownSet; rw [eA _ (by decide) (by decide) (by decide)]
  have hnoi : ∀ v : Fin n, σ.a aOWN v.val ≠ i := by
    intro v hv
    have : v ∈ ownSet n σ i := by simp [ownSet, hv]
    rw [hemp] at this; simp at this
  have hoc : openCount n σ' = openCount n σ := by
    unfold openCount
    rw [eNI, eA _ (by decide) (by decide) (by decide), hNI]
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := hnoi v; omega
  have eNC : σ'.v vNC = σ.v vNC := ev vNC (by decide)
  have eHP : σ'.v vHP = σ.v vHP := ev vHP (by decide)
  refine
    { ni_le := by rw [eNI, eNC]; omega
      nc_pos := by rw [eNC]; exact hT.nc_pos
      bound := by rw [eNC, hoc]; exact hT.bound
      own_lt := fun v hv => by rw [eA _ (by decide) (by decide) (by decide), eNC]; exact hT.own_lt v hv
      open_W := fun j h1 h2 => by
        rw [hown]; rw [eNI] at h1; rw [eNC] at h2; exact hT.open_W j (by omega) h2
      done := ?_
      node := fun j hj => by
        rw [hS, eA _ (by decide) (by decide) (by decide), eA aNSL (by decide) (by decide)
          (by decide), eHP]
        exact hT.node j (eNC ▸ hj)
      root := by rw [eA aNSL (by decide) (by decide) (by decide)]; exact hT.root
      sizes := fun hB j hj => by rw [hS]; exact hT.sizes hB j (eNC ▸ hj)
      tp := fun x hx hx' => by rw [ev x hx']; exact hT.tp x hx hx'
      prot := fun A hA => by
        rw [eA A (by rcases hA with h | h | h | h | h <;> subst h <;> decide)
          (by rcases hA with h | h | h | h | h <;> subst h <;> decide)
          (by rcases hA with h | h | h | h | h <;> subst h <;> decide)]
        exact hT.prot A hA
      ra := hT.ra
      rh := hT.rh
      z := by rw [ev vZ (by decide)]; exact hT.z }
  intro j hj
  rw [eNI] at hj
  by_cases hji : j = i
  · subst hji
    left
    refine ⟨by rw [hT.open_W j (by omega) hlt]; exact hemp, by simp [σ'], by simp [σ']⟩
  · rcases hT.done j (by omega) with ⟨h1, h2, h3⟩ | ⟨c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    · left
      exact ⟨h1, by simp [σ', Function.update_of_ne hji, h2], by simp [σ', Function.update_of_ne hji, h3]⟩
    · right
      have hXj : Xlist σ' j = Xlist σ j := by
        unfold Xlist heapList
        simp [σ', Function.update_of_ne hji]
      refine ⟨c', by simp [σ', Function.update_of_ne hji, h1], by simp [σ', Function.update_of_ne hji, h2],
        h3, by rw [eNC]; exact h4, by rw [hXj]; exact h5, ?_, by rw [hXj]; exact h7, ?_,
        by rw [hXj]; exact h9⟩
      · simp only [σ', AState.setV_a, AState.setA_a, AState.setV_v]
        simp [Function.update_of_ne hji, Function.update_apply]
        exact h6
      · rw [hXj, hS, hS, hS]; exact h8

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

variable (n : ℕ) (edge : Fin n → Fin n → Bool)

/-- `PF` only depends on protected data. -/
def PFStable (PF : AState → Prop) : Prop :=
  ∀ σ σ', PF σ → (∀ A, TProt A → σ'.a A = σ.a A) → (∀ x, TPVar x → x ≠ vNI → σ'.v x = σ.v x) →
    σ'.ra = σ.ra → PF σ'

theorem runs_procNode {PF : AState → Prop} {Bnd : Prop} {β wx : ℕ} {split : Stmt} {cb : ℕ → ℕ}
    (hS : SplitSpec n edge PF Bnd β wx split cb) (hPF : PFStable PF) (hcb : Monotone cb)
    (σ0 σ : AState) (m : Mem) (Wg : ℕ → Finset (Fin n)) (hR : Rel (layout n) σ m)
    (hT : TreeInv n edge Bnd β wx σ0 σ Wg) (hPF0 : PF σ0) (hN0 : σ0.v vN = n)
    (hlt : σ.v vNI < σ.v vNC) :
    Runs (procNode n split) m (fun m' k => (Bnd → k ≤ 10 * n + 20 + cb β) ∧
      ∃ σ' Wg', Rel (layout n) σ' m' ∧ TreeInv n edge Bnd β wx σ0 σ' Wg' ∧
        treeMeasure n σ' < treeMeasure n σ ∧ σ'.v vNI = σ.v vNI + 1) := by
  have hL := layout_wf n
  set L := layout n
  have hN : σ.v vN = n := by rw [hT.tp vN (by simp [TPVar]) (by decide), hN0]
  set i := σ.v vNI
  set c := σ.v vNC
  unfold procNode
  refine (runs_count n σ m hR hN).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, hWL1, hfr1, ha1, hh1, hr1, hra1, hrh1⟩
  have hT1 : TreeInv n edge Bnd β wx σ0 σ1 Wg := hT.scratch (fun x hx => hfr1 x
    (by rcases hx with h | h | h | h <;> [subst h; subst h; subst h; skip] <;>
      first | decide | (rcases h with h | h | h | h | h <;> subst h <;> decide))
    (by rcases hx with h | h | h | h <;> [subst h; subst h; subst h; skip] <;>
      first | decide | (rcases h with h | h | h | h | h <;> subst h <;> decide))
    (by rcases hx with h | h | h | h <;> [subst h; subst h; subst h; skip] <;>
      first | decide | (rcases h with h | h | h | h | h <;> subst h <;> decide)))
    ha1 hh1 hra1 hrh1
  have e1NI : σ1.v vNI = i := hfr1 vNI (by decide) (by decide) (by decide)
  have e1NC : σ1.v vNC = c := hfr1 vNC (by decide) (by decide) (by decide)
  have e1Z : σ1.v vZ = 0 := hT1.z
  have hown1 : ownSet n σ1 i = ownSet n σ i := by unfold ownSet; rw [ha1]
  have hoc1 : openCount n σ1 = openCount n σ := by unfold openCount; rw [ha1, e1NI]
  have hμ1 : treeMeasure n σ1 = treeMeasure n σ := by unfold treeMeasure; rw [hoc1, e1NI, e1NC]
  have hPF1 : PF σ1 := hPF σ0 σ1 hPF0 hT1.prot hT1.tp hT1.ra
  apply Runs.seq
  apply Runs.ite
  · -- split
    intro hc
    rw [cGt_eval hL hR1 (nv_lt n vWL (by decide)) (nv_lt n vZ (by decide)), e1Z, hWL1] at hc
    have hne : (ownSet n σ1 i).Nonempty := by rw [hown1]; exact Finset.card_pos.1 hc
    have hcard := ownSet_card_le n σ1 i e1NI
    have hb : c + 2 * openCount n σ1 ≤ 2 * n + 1 := by have := hT1.bound; rwa [e1NC] at this
    have hc1 : 1 ≤ (ownSet n σ1 i).card := Finset.card_pos.2 hne
    have hWi : Wg i = ownSet n σ1 i := hT1.open_W i (by rw [e1NI]) (by rw [e1NC]; exact hlt)
    obtain ⟨hn1, hn2, hn3⟩ := hT1.node i (by rw [e1NC]; exact hlt)
    refine (hS σ1 m1 i c hR1 hPF1 e1NI e1NC (by omega) hlt hne (fun v hv => by
      rw [← e1NC]; exact hT1.own_lt v hv) (by rw [← hWi]; exact hn1) hn2 hn3 e1Z
      (by rw [hT1.tp vN (by simp [TPVar]) (by decide), hN0])).mono ?_
    rintro m2 k2 ⟨hk2, σ2, hR2, hP⟩
    have hNI2 : σ2.v vNI = i := by rw [hP.tp vNI (by simp [TPVar]), e1NI]
    refine (runs_incv hL hR2 (writable n vNI (by decide) (by decide))).mono ?_
    rintro m3 _ ⟨rfl, hR3⟩
    rw [hNI2] at hR3
    refine ⟨fun hB => ?_, σ2.setV vNI (i + 1), _, hR3,
      treeInv_after_split n edge (PF := PF) σ0 σ1 σ2 Wg i c hT1 e1NI e1NC hlt hP, ?_, by simp [i]⟩
    · have := hcb (hT1.sizes hB i (by rw [e1NC]; exact hlt))
      have := hk2 hB
      omega
    · rw [← hμ1]
      have hoc := openCount_split n σ1 σ2 i c e1NI hlt hP.own_keep hP.own_new
      have hXne := toFin_ne_empty n _ hP.vX hP.X_ne
      have hXcard : 1 ≤ ((ownSet n σ1 i).filter (fun v => σ2.a aOWN v.val = i)).card := by
        rw [← hP.X_def]; exact Finset.card_pos.2 hXne
      unfold treeMeasure openCount
      simp only [AState.setV_v, Function.update_self, AState.setV_a]
      rw [Function.update_of_ne (by decide), hP.nc, e1NI, e1NC]
      unfold openCount at hoc
      rw [e1NI] at hoc
      omega
  · -- leaf
    intro hc
    rw [cGt_eval hL hR1 (nv_lt n vWL (by decide)) (nv_lt n vZ (by decide)), e1Z, hWL1] at hc
    have hemp : ownSet n σ1 i = ∅ := by
      rw [hown1]; exact Finset.card_eq_zero.1 (Nat.eq_zero_of_not_pos hc)
    have hi2 : i < 2 * n + 2 := by
      have := hT1.bound; rw [e1NC] at this; omega
    unfold leafStmt
    refine (runs_seta hL hR1 (arr_lt n aNXL (by decide)) (nv_lt n vNI (by decide))
      (nv_lt n vZ (by decide)) (by
        simp [L, layout, asize, hsize, NA, e1NI, aNXL]; omega)).then ?_
    rintro m2 _ ⟨rfl, hR2⟩
    refine (runs_seta hL hR2 (arr_lt n aNCA (by decide)) (nv_lt n vNI (by decide))
      (nv_lt n vZ (by decide)) (by
        simp [L, layout, asize, hsize, NA, e1NI, aNCA]; omega)).then ?_
    rintro m3 _ ⟨rfl, hR3⟩
    refine (runs_seta hL hR3 (arr_lt n aNCB (by decide)) (nv_lt n vNI (by decide))
      (nv_lt n vZ (by decide)) (by
        simp [L, layout, asize, hsize, NA, e1NI, aNCB]; omega)).mono ?_
    rintro m4 _ ⟨rfl, hR4⟩
    refine (runs_incv hL hR4 (writable n vNI (by decide) (by decide))).mono ?_
    rintro m5 _ ⟨rfl, hR5⟩
    simp only [AState.setA_v, e1NI, e1Z] at hR5
    refine ⟨fun _ => by omega, _, Wg, hR5,
      treeInv_after_leaf n edge σ0 σ1 Wg i hT1 e1NI (by rw [e1NC]; exact hlt) hemp, ?_,
      by simp [i]⟩
    rw [← hμ1]
    unfold treeMeasure openCount
    simp only [AState.setV_v, Function.update_self, AState.setV_a, AState.setA_v, AState.setA_a]
    rw [Function.update_of_ne (by decide), e1NC, e1NI]
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide)]
    have : (Finset.univ.filter (fun v : Fin n => i + 1 ≤ σ1.a aOWN v.val)) =
        Finset.univ.filter (fun v : Fin n => i ≤ σ1.a aOWN v.val) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : σ1.a aOWN v.val ≠ i := by
        intro hv
        have : v ∈ ownSet n σ1 i := by simp [ownSet, hv]
        rw [hemp] at this; simp at this
      omega
    rw [this]
    omega

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

variable (n : ℕ) (edge : Fin n → Fin n → Bool)

def treeLoop (n : ℕ) (split : Stmt) : Stmt := .loop ((layout n).cGt vNC vNI) (procNode n split)

theorem runs_treeLoop {PF : AState → Prop} {Bnd : Prop} {β wx : ℕ} {split : Stmt} {cb : ℕ → ℕ}
    (hS : SplitSpec n edge PF Bnd β wx split cb) (hPF : PFStable PF) (hcb : Monotone cb)
    (σ0 σ : AState) (m : Mem) (Wg : ℕ → Finset (Fin n)) (hR : Rel (layout n) σ m)
    (hT : TreeInv n edge Bnd β wx σ0 σ Wg) (hPF0 : PF σ0) (hN0 : σ0.v vN = n) (acc0 : ℕ)
    (hacc : Bnd → acc0 ≤ σ.v vNI * (10 * n + 22 + cb β)) :
    Runs (treeLoop n split) m (fun m' k => (Bnd → acc0 + k ≤ (2 * n + 2) * (10 * n + 22 + cb β)) ∧
      ∃ σ' Wg', Rel (layout n) σ' m' ∧ TreeInv n edge Bnd β wx σ0 σ' Wg' ∧
        σ'.v vNI = σ'.v vNC) := by
  have hL := layout_wf n
  unfold treeLoop
  have := Runs.loop' (c := (layout n).cGt vNC vNI) (b := procNode n split)
    (fun m' a v => ∃ σ' Wg', Rel (layout n) σ' m' ∧ TreeInv n edge Bnd β wx σ0 σ' Wg' ∧
      v = treeMeasure n σ' ∧ (Bnd → a ≤ σ'.v vNI * (10 * n + 22 + cb β)))
    (Q := fun m' a => (Bnd → a ≤ (2 * n + 2) * (10 * n + 22 + cb β)) ∧
      ∃ σ' Wg', Rel (layout n) σ' m' ∧ TreeInv n edge Bnd β wx σ0 σ' Wg' ∧ σ'.v vNI = σ'.v vNC)
    (by
      rintro m' a v ⟨σ', Wg', hR', hT', rfl, hA⟩ hc
      rw [cGt_eval hL hR' (nv_lt n vNC (by decide)) (nv_lt n vNI (by decide))] at hc
      refine (runs_procNode n edge hS hPF hcb σ0 σ' m' Wg' hR' hT' hPF0 hN0 hc).mono ?_
      rintro m'' k ⟨hk, σ'', Wg'', hR'', hT'', hμ, hNI⟩
      refine ⟨_, hμ, σ'', Wg'', hR'', hT'', rfl, fun hB => ?_⟩
      have := hk hB; have := hA hB
      rw [hNI, Nat.succ_mul]
      omega)
    (by
      rintro m' a v ⟨σ', Wg', hR', hT', rfl, hA⟩ hc
      rw [cGt_eval hL hR' (nv_lt n vNC (by decide)) (nv_lt n vNI (by decide))] at hc
      have heq : σ'.v vNI = σ'.v vNC := le_antisymm hT'.ni_le (by omega)
      refine ⟨fun hB => ?_, σ', Wg', hR', hT', heq⟩
      have := hA hB
      have hb := hT'.bound
      have hle : σ'.v vNI ≤ 2 * n + 1 := by omega
      have : σ'.v vNI * (10 * n + 22 + cb β) ≤ (2 * n + 1) * (10 * n + 22 + cb β) :=
        Nat.mul_le_mul_right _ hle
      nlinarith)
    _ m acc0 ⟨σ, Wg, hR, hT, rfl, hacc⟩
  exact this

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

variable (n : ℕ) (edge : Fin n → Fin n → Bool)

def treeInit (σ : AState) : AState := (((σ.setV vZ 0).setV vNC 1).setV vNI 0).setV vHP 0

def treePhase (n : ℕ) (split : Stmt) : Stmt :=
  let L := layout n
  L.setv vZ 0 ;; L.setv vNC 1 ;; L.setv vNI 0 ;; L.setv vHP 0 ;; treeLoop n split

theorem treeInv_init {Bnd : Prop} {β wx : ℕ} (σ : AState) (hOWN : ∀ v < n, σ.a aOWN v = 0)
    (hNSB : σ.a aNSB 0 = 0) (hNSL : σ.a aNSL 0 = 0) :
    TreeInv n edge Bnd β wx (treeInit σ) (treeInit σ) (fun j => if j = 0 then Finset.univ else ∅) := by
  set σ0 := treeInit σ
  have eNI : σ0.v vNI = 0 := by simp [σ0, treeInit]
  have eNC : σ0.v vNC = 1 := by simp [σ0, treeInit]
  have eHP : σ0.v vHP = 0 := by simp [σ0, treeInit]
  have ea : σ0.a = σ.a := rfl
  have hS0 : Slist σ0 0 = [] := by simp [Slist, heapList, ea, hNSL]
  have hoc : openCount n σ0 = n := by
    unfold openCount; rw [eNI]; simp
  refine
    { ni_le := by rw [eNI, eNC]; omega
      nc_pos := by rw [eNC]; omega
      bound := by rw [eNC, hoc]; omega
      own_lt := fun v hv => by rw [ea, hOWN v hv, eNC]; omega
      open_W := fun j h1 h2 => by
        rw [eNI] at h1; rw [eNC] at h2
        have : j = 0 := by omega
        subst this
        ext v; simp [ownSet, ea, hOWN v.val v.isLt]
      done := fun j hj => by rw [eNI] at hj; omega
      node := fun j hj => by
        rw [eNC] at hj
        have : j = 0 := by omega
        subst this
        refine ⟨?_, by rw [hS0]; exact ⟨List.nodup_nil, by simp⟩, ?_⟩
        · rw [hS0]
          refine ⟨by simp [toFin], fun u _ v _ => ?_⟩
          simp
        · rw [ea, eHP, hNSB, hNSL]; unfold Below; omega
      root := ⟨by simp, by rw [ea, hNSL]⟩
      sizes := fun _ j hj => by
        rw [eNC] at hj
        have : j = 0 := by omega
        subst this; rw [hS0]; simp
      tp := fun x _ _ => rfl
      prot := fun A _ => rfl
      ra := rfl
      rh := rfl
      z := by simp [σ0, treeInit] }

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys

variable (n : ℕ) (edge : Fin n → Fin n → Bool)

theorem runs_treePhase {PF : AState → Prop} {Bnd : Prop} {β wx : ℕ} {split : Stmt} {cb : ℕ → ℕ}
    (hS : SplitSpec n edge PF Bnd β wx split cb) (hPF : PFStable PF) (hcb : Monotone cb)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hOWN : ∀ v < n, σ.a aOWN v = 0)
    (hNSB : σ.a aNSB 0 = 0) (hNSL : σ.a aNSL 0 = 0) (hN : σ.v vN = n)
    (hPF0 : PF (treeInit σ)) :
    Runs (treePhase n split) m (fun m' k => (Bnd → k ≤ 4 + (2 * n + 2) * (10 * n + 22 + cb β)) ∧
      ∃ σ' Wg', Rel (layout n) σ' m' ∧ TreeInv n edge Bnd β wx (treeInit σ) σ' Wg' ∧
        σ'.v vNI = σ'.v vNC) := by
  have hL := layout_wf n
  unfold treePhase
  refine (runs_setv hL hR (writable n vZ (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_setv hL hR1 (writable n vNC (by decide) (by decide)) 1).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_setv hL hR2 (writable n vNI (by decide) (by decide)) 0).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_setv hL hR3 (writable n vHP (by decide) (by decide)) 0).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  have hT0 := treeInv_init n edge (Bnd := Bnd) (β := β) (wx := wx) σ hOWN hNSB hNSL
  refine (runs_treeLoop n edge hS hPF hcb (treeInit σ) (treeInit σ) m4 _ hR4 hT0 hPF0
    (by simp [treeInit, hN]) 0 (fun _ => by simp)).mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨fun hB => by have := hk hB; omega, h⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/DPBits.lean =====
section
/-! # Binary encodings of subsets of a list -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL.Bits

/-- `Σ_{k<j, f k} 2^k` -/
def bsum (f : ℕ → Bool) (j : ℕ) : ℕ := ∑ k ∈ Finset.range j, if f k then 2 ^ k else 0

theorem bsum_succ (f : ℕ → Bool) (j : ℕ) :
    bsum f (j + 1) = bsum f j + (if f j then 2 ^ j else 0) := by
  unfold bsum; rw [Finset.sum_range_succ]

theorem bsum_lt (f : ℕ → Bool) : ∀ j, bsum f j < 2 ^ j := by
  intro j
  induction j with
  | zero => simp [bsum]
  | succ j ih =>
      rw [bsum_succ, pow_succ]
      split_ifs <;> omega

theorem testBit_bsum (f : ℕ → Bool) : ∀ j k, (bsum f j).testBit k = (decide (k < j) && f k) := by
  intro j
  induction j with
  | zero => intro k; simp [bsum]
  | succ j ih =>
      intro k
      rw [bsum_succ]
      have hlt := bsum_lt f j
      by_cases hf : f j
      · rw [if_pos hf, Nat.add_comm]
        rcases Nat.lt_trichotomy k j with h | h | h
        · rw [Nat.testBit_two_pow_add_gt h, ih k]
          simp [h, show k < j + 1 by omega]
        · subst h
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
          simp [hf]
        · have : 2 ^ j + bsum f j < 2 ^ k := by
            have : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
            rw [pow_succ] at this; omega
          rw [Nat.testBit_lt_two_pow this]
          simp [show ¬ k < j + 1 by omega]
      · rw [if_neg hf, Nat.add_zero, ih k]
        by_cases hk : k = j
        · subst hk; simp [hf]
        · by_cases hk' : k < j
          · simp [hk', show k < j + 1 by omega]
          · simp [hk', show ¬ k < j + 1 by omega]

/-- Decoding step: with `r = t % 2^(k+1)`, the `k`-th bit decides `2^k ≤ r`. -/
theorem decode_step (t k : ℕ) :
    (2 ^ k ≤ t % 2 ^ (k + 1) ↔ t.testBit k = true) ∧
      t % 2 ^ (k + 1) - (if t.testBit k then 2 ^ k else 0) = t % 2 ^ k := by
  have h1 : t % 2 ^ (k + 1) = t % 2 ^ k + 2 ^ k * (t / 2 ^ k % 2) := Nat.mod_pow_succ
  have h2 : t % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hb : t.testBit k = true ↔ t / 2 ^ k % 2 = 1 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    simp [Nat.one_and_eq_mod_two]
  have hb2 : t / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  constructor
  · rw [hb, h1]
    constructor
    · intro h; by_contra hne
      have : t / 2 ^ k % 2 = 0 := by omega
      rw [this] at h; omega
    · intro h; rw [h]; omega
  · by_cases ht : t.testBit k = true
    · rw [if_pos ht, h1, hb.1 ht]; omega
    · rw [if_neg ht, h1]
      have : t / 2 ^ k % 2 = 0 := by
        have := hb.not.1 ht; omega
      rw [this]; simp

theorem mod_two_pow_of_lt (t m : ℕ) (h : t < 2 ^ m) : t % 2 ^ m = t := Nat.mod_eq_of_lt h

end WSL.Bits
end

-- ===== from Solutions/WS/DPDefs.lean =====
section
/-! # Definitions for the dynamic program -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

/-- The subset of the list `l` selected by the bits of `t`. -/
def decodeSet (n : ℕ) (l : List ℕ) (t : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∃ k < l.length, l.getD k 0 = v.val ∧ t.testBit k = true)

/-- The index of the subset `T ∩ l` of the list `l`. -/
noncomputable def idxOf (n : ℕ) (l : List ℕ) (T : Finset (Fin n)) : ℕ :=
  bsum (fun k => decide (∃ v ∈ T, v.val = l.getD k 0)) l.length

theorem idxOf_lt (n : ℕ) (l : List ℕ) (T : Finset (Fin n)) : idxOf n l T < 2 ^ l.length :=
  bsum_lt _ _

theorem decodeSet_idxOf (n : ℕ) (l : List ℕ) (T : Finset (Fin n)) :
    decodeSet n l (idxOf n l T) = T ∩ toFin n l := by
  ext v
  simp only [decodeSet, idxOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
    toFin, testBit_bsum, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk, hkv, -, w, hw, hwk⟩
    have : w = v := Fin.ext (by rw [hwk, hkv])
    subst this
    refine ⟨hw, ?_⟩
    rw [← hkv, List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · rintro ⟨hvT, hvl⟩
    obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem hvl
    refine ⟨k, hk, by rw [List.getD_eq_getElem _ _ hk, hkv], hk, v, hvT, ?_⟩
    rw [List.getD_eq_getElem _ _ hk, hkv]

theorem decodeSet_sub (n : ℕ) (l : List ℕ) (t : ℕ) : decodeSet n l t ⊆ toFin n l := by
  intro v hv
  simp only [decodeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨k, hk, hkv, _⟩ := hv
  simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hkv, List.getD_eq_getElem _ _ hk]
  exact List.getElem_mem hk

/-- Every subset of the list is decoded from some index. -/
theorem exists_decode (n : ℕ) (l : List ℕ) (T : Finset (Fin n)) (hT : T ⊆ toFin n l) :
    ∃ t < 2 ^ l.length, decodeSet n l t = T :=
  ⟨idxOf n l T, idxOf_lt n l T, by rw [decodeSet_idxOf, Finset.inter_eq_left.2 hT]⟩

/-- The mark array `MRK` represents the set `T`. -/
def MarkRep (n : ℕ) (σ : AState) (T : Finset (Fin n)) : Prop :=
  ∀ v : Fin n, σ.a aMRK v.val = if v ∈ T then 1 else 0

/-- The set represented by a bitmap at heap position `p`. -/
def bmSet (n : ℕ) (σ : AState) (p : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => σ.h (p + v.val) = 1)

/-- A bitmap: `n` cells, each `0` or `1`. -/
def IsBM (n : ℕ) (σ : AState) (p : ℕ) : Prop := ∀ v < n, σ.h (p + v) ≤ 1

end Solver
end WSL
end

-- ===== from Solutions/WS/DPProcs.lean =====
section
/-! # Procedures used by the dynamic program -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

abbrev vKd : ℕ := 48
abbrev vRd : ℕ := 49
abbrev vPd : ℕ := 50
abbrev vXd : ℕ := 51
abbrev vVd : ℕ := 52
abbrev vMd : ℕ := 53
abbrev vIdx : ℕ := 54
abbrev vOK : ℕ := 55
abbrev vK2 : ℕ := 56
abbrev vRowX : ℕ := 57
abbrev vAd : ℕ := 58
abbrev vYd : ℕ := 59
abbrev vLB : ℕ := 60
abbrev vLL : ℕ := 61
abbrev vTT : ℕ := 62
abbrev vLB2 : ℕ := 63
abbrev vLL2 : ℕ := 64

structure DPCtx (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (σ : AState) : Prop where
  N : σ.v vN = n
  Z : σ.v vZ = 0
  pow : ∀ k ≤ n + 1, σ.a aPOW2 k = 2 ^ k
  adj : ∀ u < n, ∀ v < n, σ.a aADJ (u * n + v) = adjBit n edge u v
  row : ∀ u < n, σ.a aROW u = u * n
  wt : ∀ i (h : i < n), σ.ra raWT i = weight ⟨i, h⟩

@[simp] theorem asize_POW2 (n : ℕ) : (layout n).asize aPOW2 = n + 2 := by
  simp [layout, asize, hsize, NA, aPOW2, aPATCH, aPOW, aADJ, aNB]
@[simp] theorem asize_MRK (n : ℕ) : (layout n).asize aMRK = n := by
  simp [layout, asize, hsize, NA, aMRK, aPATCH, aPOW, aADJ, aNB]

theorem VList.length_le {n : ℕ} {l : List ℕ} (h : VList n l) : l.length ≤ n := by
  have : l.toFinset ⊆ Finset.range n := by
    intro x hx; simp only [List.mem_toFinset] at hx; simpa using h.2 x hx
  have h1 := Finset.card_le_card this
  rw [List.toFinset_card_of_nodup h.1, Finset.card_range] at h1
  exact h1

theorem heapList_getD (σ : AState) (b len k : ℕ) (hk : k < len) :
    (heapList σ b len).getD k 0 = σ.h (b + k) := by
  simp [heapList, List.getD_eq_getElem?_getD, hk]

theorem heapList_length (σ : AState) (b len : ℕ) : (heapList σ b len).length = len := by
  simp [heapList]

/-- Partially decoded set: positions `≥ K`. -/
def decodeFrom (n : ℕ) (l : List ℕ) (t K : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => ∃ k < l.length, K ≤ k ∧ l.getD k 0 = v.val ∧ t.testBit k = true)

theorem decodeFrom_zero (n : ℕ) (l : List ℕ) (t : ℕ) : decodeFrom n l t 0 = decodeSet n l t := by
  ext v; simp [decodeFrom, decodeSet]

theorem decodeFrom_len (n : ℕ) (l : List ℕ) (t : ℕ) : decodeFrom n l t l.length = ∅ := by
  ext v; simp only [decodeFrom, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  rintro ⟨k, h1, h2, _⟩; omega

theorem decodeFrom_pred (n : ℕ) (l : List ℕ) (t k : ℕ) (hk : k < l.length) (hv : l.getD k 0 < n) :
    decodeFrom n l t k = decodeFrom n l t (k + 1) ∪
      (if t.testBit k then {⟨l.getD k 0, hv⟩} else ∅) := by
  ext v
  simp only [decodeFrom, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨k', h2, h1, h3, h4⟩
    by_cases hk' : k' = k
    · subst hk'; right; rw [if_pos h4]; simp; exact Fin.ext h3.symm
    · left; exact ⟨k', h2, by omega, h3, h4⟩
  · rintro (⟨k', h2, h1, h3, h4⟩ | h)
    · exact ⟨k', h2, by omega, h3, h4⟩
    · split_ifs at h with ht
      · simp at h; subst h; exact ⟨k, hk, le_rfl, rfl, ht⟩
      · simp at h

def SMVar (x : ℕ) : Prop := x = vRd ∨ x = vKd ∨ x = vPd ∨ x = vXd ∨ x = vVd

def setMarksStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.setv vRd 0 ;; L.addv vRd vRd vTT ;; L.setv vKd 0 ;; L.addv vKd vKd vLL ;;
  .loop (L.cGt vKd vZ) (
    L.decv vKd ;; L.geta vPd aPOW2 vKd ;;
    .ite (L.cLe vPd vRd)
      (L.subv vRd vRd vPd ;; L.addv vXd vLB vKd ;; L.geth vVd vXd ;; L.seta aMRK vVd vONE)
      .skip)

theorem runs_setMarks (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hl : VList n (heapList σ (σ.v vLB) (σ.v vLL))) (ht : σ.v vTT < 2 ^ σ.v vLL)
    (T : Finset (Fin n)) (hM : MarkRep n σ T) :
    Runs (setMarksStmt n) m (fun m' k => k ≤ 14 * σ.v vLL + 6 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      MarkRep n σ' (T ∪ decodeSet n (heapList σ (σ.v vLB) (σ.v vLL)) (σ.v vTT)) ∧
      Frame SMVar (fun A => A = aMRK) σ σ') := by
  have hL := layout_wf n
  set L := layout n
  set l := heapList σ (σ.v vLB) (σ.v vLL)
  set t := σ.v vTT
  set len := σ.v vLL
  have hlen : l.length = len := heapList_length _ _ _
  have hlen_n : len ≤ n := hlen ▸ hl.length_le
  unfold setMarksStmt
  refine (runs_setv hL hR (writable n vRd (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_addv hL hR1 (writable n vRd (by decide) (by decide)) (nv_lt n vRd (by decide))
    (nv_lt n vTT (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_setv hL hR2 (writable n vKd (by decide) (by decide)) 0).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_addv hL hR3 (writable n vKd (by decide) (by decide)) (nv_lt n vKd (by decide))
    (nv_lt n vLL (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  set σ4 := (((σ.setV vRd 0).setV vRd ((σ.setV vRd 0).v vRd + (σ.setV vRd 0).v vTT)).setV vKd 0).setV
    vKd ((((σ.setV vRd 0).setV vRd ((σ.setV vRd 0).v vRd + (σ.setV vRd 0).v vTT)).setV vKd 0).v vKd +
      (((σ.setV vRd 0).setV vRd ((σ.setV vRd 0).v vRd + (σ.setV vRd 0).v vTT)).setV vKd 0).v vLL)
  have hF4 : Frame SMVar (fun A => A = aMRK) σ σ4 :=
    (((Frame.of_setV vRd 0 (by simp [SMVar])).setV vRd _ (by simp [SMVar])).setV vKd 0
      (by simp [SMVar])).setV vKd _ (by simp [SMVar])
  have h4K : σ4.v vKd = len := by simp [σ4, Function.update_apply, len]
  have h4R : σ4.v vRd = t % 2 ^ len := by
    simp [σ4, Function.update_apply, t]; exact (Nat.mod_eq_of_lt ht).symm
  have := Runs.loop' (c := L.cGt vKd vZ) (b := L.decv vKd ;; L.geta vPd aPOW2 vKd ;;
      .ite (L.cLe vPd vRd)
        (L.subv vRd vRd vPd ;; L.addv vXd vLB vKd ;; L.geth vVd vXd ;; L.seta aMRK vVd vONE)
        .skip)
    (fun m' a K => ∃ σ', Rel L σ' m' ∧ σ'.v vKd = K ∧ K ≤ len ∧ σ'.v vRd = t % 2 ^ K ∧
      MarkRep n σ' (T ∪ decodeFrom n l t K) ∧ Frame SMVar (fun A => A = aMRK) σ σ' ∧
      a ≤ 4 + 14 * (len - K))
    (Q := fun m' a => a ≤ 14 * len + 6 ∧ ∃ σ', Rel L σ' m' ∧
      MarkRep n σ' (T ∪ decodeSet n l t) ∧ Frame SMVar (fun A => A = aMRK) σ σ')
    (by
      rintro m' a K ⟨σ', hR', hK, hKl, hRr, hM', hF', ha⟩ hc
      rw [cGt_eval hL hR' (nv_lt n vKd (by decide)) (nv_lt n vZ (by decide)),
        hF'.v vZ (by simp [SMVar]), hC.Z, hK] at hc
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
      have hkl : k < l.length := by omega
      have hvk : l.getD k 0 < n := hl.2 _ (by rw [List.getD_eq_getElem _ _ hkl]; exact List.getElem_mem hkl)
      have hlk : l.getD k 0 = σ.h (σ.v vLB + k) := heapList_getD σ _ _ k (by omega)
      refine (runs_decv hL hR' (writable n vKd (by decide) (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_geta hL hR1 (writable n vPd (by decide) (by decide)) (arr_lt n aPOW2 (by decide))
        (nv_lt n vKd (by decide)) (by simp [L, hK]; omega)).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      set σ2 := (σ'.setV vKd (σ'.v vKd - 1)).setV vPd ((σ'.setV vKd (σ'.v vKd - 1)).a aPOW2
        ((σ'.setV vKd (σ'.v vKd - 1)).v vKd))
      have hpow' : ∀ k' ≤ n + 1, σ'.a aPOW2 k' = 2 ^ k' := by
        rw [hF'.a aPOW2 (by decide)]; exact hC.pow
      have h2P : σ2.v vPd = 2 ^ k := by simp [σ2, hK, hpow' k (by omega)]
      have h2R : σ2.v vRd = t % 2 ^ (k + 1) := by simp [σ2, hRr]
      have h2K : σ2.v vKd = k := by simp [σ2, hK]
      obtain ⟨hstep1, hstep2⟩ := decode_step t k
      have hF2 : Frame SMVar (fun A => A = aMRK) σ σ2 :=
        (hF'.setV vKd _ (by simp [SMVar])).setV vPd _ (by simp [SMVar])
      apply Runs.ite
      · intro hc2
        rw [cLe_eval hL hR2 (nv_lt n vPd (by decide)) (nv_lt n vRd (by decide)), h2P, h2R,
          hstep1] at hc2
        refine (runs_subv hL hR2 (writable n vRd (by decide) (by decide)) (nv_lt n vRd (by decide))
          (nv_lt n vPd (by decide))).then ?_
        rintro m3 _ ⟨rfl, hR3⟩
        refine (runs_addv hL hR3 (writable n vXd (by decide) (by decide)) (nv_lt n vLB (by decide))
          (nv_lt n vKd (by decide))).then ?_
        rintro m4 _ ⟨rfl, hR4⟩
        refine (runs_geth hL hR4 (writable n vVd (by decide) (by decide))
          (nv_lt n vXd (by decide))).then ?_
        rintro m5 _ ⟨rfl, hR5⟩
        obtain ⟨σ5, hσ5, hR5⟩ := hR5.gen
        have hLB : σ2.v vLB = σ.v vLB := hF2.v vLB (by simp [SMVar])
        have hh2 : σ2.h = σ.h := hF2.h
        have h5V : σ5.v vVd = l.getD k 0 := by
          rw [hσ5]
          simp only [AState.setV_v, Function.update_self, AState.setV_h]
          rw [Function.update_of_ne (show vLB ≠ vRd by decide),
            Function.update_of_ne (show vKd ≠ vRd by decide), hLB, h2K, hh2, hlk]
        have h5K : σ5.v vKd = k := by rw [hσ5]; simp [Function.update_apply, h2K]
        have h5R : σ5.v vRd = t % 2 ^ k := by
          rw [hσ5]
          simp only [AState.setV_v]
          rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
            Function.update_self, h2R, h2P]
          have := hstep2; rw [if_pos hc2] at this; exact this
        have hone : σ5.v vONE = 1 := by
          have := hR5.one; simpa [L, layout] using this
        have ha5 : σ5.a aMRK = σ'.a aMRK := by rw [hσ5]; simp [σ2]
        have hF5 : Frame SMVar (fun A => A = aMRK) σ σ5 := by
          rw [hσ5]
          exact ((hF2.setV vRd _ (by simp [SMVar])).setV vXd _ (by simp [SMVar])).setV vVd _
            (by simp [SMVar])
        refine (runs_seta hL hR5 (arr_lt n aMRK (by decide)) (nv_lt n vVd (by decide))
          (nv_lt n vONE (by decide)) (by simp only [L, asize_MRK]; rw [h5V]; exact hvk)).mono ?_
        rintro m6 _ ⟨rfl, hR6⟩
        refine ⟨k, by omega, _, hR6, by simp [h5K], by omega, by simp [h5R], ?_,
          hF5.setA aMRK _ _ rfl, by omega⟩
        intro v
        simp only [AState.setA_a, Function.update_self, h5V, hone, ha5]
        rw [decodeFrom_pred n l t k hkl hvk, if_pos hc2]
        by_cases hv : v.val = l.getD k 0
        · rw [hv, Function.update_self]
          have : v = ⟨l.getD k 0, hvk⟩ := Fin.ext hv
          subst this; simp
        · rw [Function.update_of_ne hv, hM' v]
          have hv' : ¬ (v.val = l[k]?.getD 0) := by rwa [← List.getD_eq_getElem?_getD]
          simp [Fin.ext_iff, hv']
      · intro hc2
        rw [cLe_eval hL hR2 (nv_lt n vPd (by decide)) (nv_lt n vRd (by decide)), h2P, h2R,
          hstep1] at hc2
        refine Runs.skip ?_
        refine ⟨k, by omega, σ2, hR2, h2K, by omega, ?_, ?_, hF2, by omega⟩
        · rw [h2R]; have := hstep2; rw [if_neg hc2, Nat.sub_zero] at this; exact this
        · intro v
          rw [show σ2.a aMRK = σ'.a aMRK by simp [σ2], hM' v,
            decodeFrom_pred n l t k hkl hvk, if_neg hc2, Finset.union_empty])
    (by
      rintro m' a K ⟨σ', hR', hK, hKl, hRr, hM', hF', ha⟩ hc
      rw [cGt_eval hL hR' (nv_lt n vKd (by decide)) (nv_lt n vZ (by decide)),
        hF'.v vZ (by simp [SMVar]), hC.Z, hK] at hc
      have : K = 0 := by omega
      subst this
      refine ⟨by omega, σ', hR', by rwa [decodeFrom_zero] at hM', hF'⟩)
    len m4 4 ⟨σ4, hR4, h4K, le_rfl, h4R, by
      rw [← hlen, decodeFrom_len, Finset.union_empty]; intro v
      rw [show σ4.a = σ.a from rfl]; exact hM v, hF4, by omega⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def clearMarksStmt (n : ℕ) : Stmt :=
  (layout n).forUpA vKd vLL
    ((layout n).addv vXd vLB vKd ;; (layout n).geth vVd vXd ;; (layout n).seta aMRK vVd vZ)

theorem toFin_take_succ (n : ℕ) (l : List ℕ) (j : ℕ) (hj : j < l.length) (hv : l.getD j 0 < n) :
    toFin n (l.take (j + 1)) = toFin n (l.take j) ∪ {⟨l.getD j 0, hv⟩} := by
  ext v
  simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
    Finset.mem_singleton, List.take_add_one, List.mem_append]
  rw [List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, List.mem_singleton, Fin.ext_iff]
  rw [List.getD_eq_getElem _ _ hj]

theorem runs_clearMarks (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hl : VList n (heapList σ (σ.v vLB) (σ.v vLL)))
    (T : Finset (Fin n)) (hM : MarkRep n σ T) :
    Runs (clearMarksStmt n) m (fun m' k => k ≤ 8 * σ.v vLL + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      MarkRep n σ' (T \ toFin n (heapList σ (σ.v vLB) (σ.v vLL))) ∧
      Frame SMVar (fun A => A = aMRK) σ σ') := by
  have hL := layout_wf n
  set L := layout n
  set l := heapList σ (σ.v vLB) (σ.v vLL)
  have hlen : l.length = σ.v vLL := heapList_length _ _ _
  unfold clearMarksStmt
  have := runs_forUpA hL vKd vLL (L.addv vXd vLB vKd ;; L.geth vVd vXd ;; L.seta aMRK vVd vZ)
    (fun j σ' acc => acc ≤ 1 + 8 * j ∧ MarkRep n σ' (T \ toFin n (l.take j)) ∧
      Frame SMVar (fun A => A = aMRK) σ σ')
    (fun m' acc => acc ≤ 8 * σ.v vLL + 2 ∧ ∃ σ', Rel L σ' m' ∧
      MarkRep n σ' (T \ toFin n l) ∧ Frame SMVar (fun A => A = aMRK) σ σ')
    (σ.v vLL) (writable n vKd (by decide) (by decide)) (nv_lt n vLL (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.setV vKd c (by simp [SMVar])⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨hacc, hM', hF'⟩
      have hjl : j < l.length := by omega
      have hvj : l.getD j 0 < n := hl.2 _ (by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl)
      have hlj : l.getD j 0 = σ.h (σ.v vLB + j) := heapList_getD σ _ _ j (by omega)
      refine (runs_addv hL hR' (writable n vXd (by decide) (by decide)) (nv_lt n vLB (by decide))
        (nv_lt n vKd (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_geth hL hR1 (writable n vVd (by decide) (by decide))
        (nv_lt n vXd (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
      have h2V : σ2.v vVd = l.getD j 0 := by
        rw [hσ2]; simp [Function.update_apply, hjv, hF'.v vLB (by simp [SMVar]), hF'.h]
        rw [← List.getD_eq_getElem?_getD]; exact hlj.symm
      have h2Z : σ2.v vZ = 0 := by
        rw [hσ2]; simp [Function.update_apply, hF'.v vZ (by simp [SMVar]), hC.Z]
      have h2a : σ2.a = σ'.a := by rw [hσ2]; rfl
      have h2K : σ2.v vKd = j := by rw [hσ2]; simp [Function.update_apply, hjv]
      have h2L : σ2.v vLL = σ.v vLL := by rw [hσ2]; simp [Function.update_apply, hNv]
      have hF2 : Frame SMVar (fun A => A = aMRK) σ σ2 := by
        rw [hσ2]; exact (hF'.setV vXd _ (by simp [SMVar])).setV vVd _ (by simp [SMVar])
      refine (runs_seta hL hR2 (arr_lt n aMRK (by decide)) (nv_lt n vVd (by decide))
        (nv_lt n vZ (by decide)) (by simp only [L, asize_MRK]; rw [h2V]; exact hvj)).mono ?_
      rintro m3 _ ⟨rfl, hR3⟩
      refine ⟨_, hR3, by simp [h2K], by simp [h2L], by omega, ?_, hF2.setA aMRK _ _ rfl⟩
      intro v
      simp only [AState.setA_a, Function.update_self, h2V, h2Z, h2a]
      rw [toFin_take_succ n l j hjl hvj]
      by_cases hv : v.val = l.getD j 0
      · rw [hv, Function.update_self]
        have : v = ⟨l.getD j 0, hvj⟩ := Fin.ext hv
        subst this; simp
      · rw [Function.update_of_ne hv, hM' v]
        have hne : v ≠ ⟨l.getD j 0, hvj⟩ := fun e => hv (by rw [e])
        have : (v ∈ toFin n (l.take j) ∪ {⟨l.getD j 0, hvj⟩}) ↔ v ∈ toFin n (l.take j) := by
          rw [Finset.mem_union, Finset.mem_singleton]
          exact ⟨fun h => h.elim id (fun h' => absurd h' hne), Or.inl⟩
        simp only [Finset.mem_sdiff, this])
    (by
      intro σ' m' acc hR' hjv _ ⟨hacc, hM', hF'⟩
      refine ⟨by omega, σ', hR', ?_, hF'⟩
      have : l.take (σ.v vLL) = l := by rw [← hlen, List.take_length]
      rwa [this] at hM')
    σ m 0 hR rfl ⟨by omega, by
      have : toFin n ([] : List ℕ) = ∅ := by ext v; simp [toFin]
      simpa [this] using hM, Frame.refl σ⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

def idxStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.setv vIdx 0 ;; L.forUpA vKd vLL (L.addv vXd vLB vKd ;; L.geth vVd vXd ;; L.geta vMd aMRK vVd ;;
    .ite (L.cGt vMd vZ) (L.geta vPd aPOW2 vKd ;; L.addv vIdx vIdx vPd) .skip)

def IVar (x : ℕ) : Prop := SMVar x ∨ x = vMd ∨ x = vIdx

theorem runs_idx (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hl : VList n (heapList σ (σ.v vLB) (σ.v vLL)))
    (T : Finset (Fin n)) (hM : MarkRep n σ T) :
    Runs (idxStmt n) m (fun m' k => k ≤ 14 * σ.v vLL + 3 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v vIdx = idxOf n (heapList σ (σ.v vLB) (σ.v vLL)) T ∧
      Frame IVar (fun _ => False) σ σ') := by
  have hL := layout_wf n
  set L := layout n
  set l := heapList σ (σ.v vLB) (σ.v vLL)
  have hlen : l.length = σ.v vLL := heapList_length _ _ _
  have hlen_n : σ.v vLL ≤ n := hlen ▸ hl.length_le
  set f : ℕ → Bool := fun k => decide (∃ v ∈ T, v.val = l.getD k 0)
  unfold idxStmt
  refine (runs_setv hL hR (writable n vIdx (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  have := runs_forUpA hL vKd vLL (L.addv vXd vLB vKd ;; L.geth vVd vXd ;; L.geta vMd aMRK vVd ;;
    .ite (L.cGt vMd vZ) (L.geta vPd aPOW2 vKd ;; L.addv vIdx vIdx vPd) .skip)
    (fun j σ' acc => acc ≤ 2 + 14 * j ∧ σ'.v vIdx = bsum f j ∧ Frame IVar (fun _ => False) σ σ')
    (fun m' acc => acc ≤ 14 * σ.v vLL + 3 ∧ ∃ σ', Rel L σ' m' ∧
      σ'.v vIdx = idxOf n l T ∧ Frame IVar (fun _ => False) σ σ')
    (σ.v vLL) (writable n vKd (by decide) (by decide)) (nv_lt n vLL (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3⟩ => ⟨h1, by simp [Function.update_of_ne (show vIdx ≠ vKd by decide), h2],
      h3.setV vKd c (by simp [IVar, SMVar])⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨hacc, hI', hF'⟩
      have hjl : j < l.length := by omega
      have hvj : l.getD j 0 < n := hl.2 _ (by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl)
      have hlj : l.getD j 0 = σ.h (σ.v vLB + j) := heapList_getD σ _ _ j (by omega)
      refine (runs_addv hL hR' (writable n vXd (by decide) (by decide)) (nv_lt n vLB (by decide))
        (nv_lt n vKd (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_geth hL hR1 (writable n vVd (by decide) (by decide))
        (nv_lt n vXd (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
      have h2V : σ2.v vVd = l.getD j 0 := by
        rw [hσ2]; simp [Function.update_apply, hjv, hF'.v vLB (by simp [IVar, SMVar]), hF'.h]
        rw [← List.getD_eq_getElem?_getD]; exact hlj.symm
      refine (runs_geta hL hR2 (writable n vMd (by decide) (by decide)) (arr_lt n aMRK (by decide))
        (nv_lt n vVd (by decide)) (by simp only [L, asize_MRK]; rw [h2V]; exact hvj)).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
      have hfj_iff : f j = true ↔ (⟨l.getD j 0, hvj⟩ : Fin n) ∈ T := by
        simp only [f, decide_eq_true_eq]
        constructor
        · rintro ⟨v, hv, hve⟩; have : v = ⟨l.getD j 0, hvj⟩ := Fin.ext hve; subst this; exact hv
        · intro h; exact ⟨_, h, rfl⟩
      have hmark : σ3.v vMd = if f j then 1 else 0 := by
        rw [hσ3]
        simp only [AState.setV_v, Function.update_self, AState.setV_a, h2V]
        rw [show σ2.a = σ'.a by rw [hσ2]; rfl, hF'.a aMRK id, hM ⟨_, hvj⟩]
        by_cases h : f j = true
        · rw [if_pos (hfj_iff.1 h), if_pos h]
        · rw [if_neg (fun h' => h (hfj_iff.2 h')), if_neg h]
      have h3Z : σ3.v vZ = 0 := by
        rw [hσ3, hσ2]; simp [Function.update_apply, hF'.v vZ (by simp [IVar, SMVar]), hC.Z]
      have h3K : σ3.v vKd = j := by rw [hσ3, hσ2]; simp [Function.update_apply, hjv]
      have h3L : σ3.v vLL = σ.v vLL := by rw [hσ3, hσ2]; simp [Function.update_apply, hNv]
      have h3I : σ3.v vIdx = bsum f j := by rw [hσ3, hσ2]; simp [Function.update_apply, hI']
      have hF3 : Frame IVar (fun _ => False) σ σ3 := by
        rw [hσ3, hσ2]
        exact ((hF'.setV vXd _ (by simp [IVar, SMVar])).setV vVd _ (by simp [IVar, SMVar])).setV
          vMd _ (by simp [IVar])
      apply Runs.ite
      · intro hc
        rw [cGt_eval hL hR3 (nv_lt n vMd (by decide)) (nv_lt n vZ (by decide)), h3Z, hmark] at hc
        have hfj : f j = true := by by_contra h; simp [h] at hc
        refine (runs_geta hL hR3 (writable n vPd (by decide) (by decide)) (arr_lt n aPOW2 (by decide))
          (nv_lt n vKd (by decide)) (by simp [L, h3K]; omega)).then ?_
        rintro m4 _ ⟨rfl, hR4⟩
        refine (runs_addv hL hR4 (writable n vIdx (by decide) (by decide))
          (nv_lt n vIdx (by decide)) (nv_lt n vPd (by decide))).mono ?_
        rintro m5 _ ⟨rfl, hR5⟩
        have hpw : σ3.a aPOW2 j = 2 ^ j := by
          rw [hσ3]; simp only [AState.setV_a]
          rw [show σ2.a = σ'.a by rw [hσ2]; rfl, hF'.a aPOW2 id]; exact hC.pow j (by omega)
        refine ⟨_, hR5, by simp [h3K], by simp [h3L], by omega, ?_, ?_⟩
        · simp [h3I, h3K, hpw, bsum_succ, hfj]
        · exact (hF3.setV vPd _ (by simp [IVar, SMVar])).setV vIdx _ (by simp [IVar])
      · intro hc
        rw [cGt_eval hL hR3 (nv_lt n vMd (by decide)) (nv_lt n vZ (by decide)), h3Z, hmark] at hc
        have hfj : f j = false := by by_contra h; simp at h; simp [h] at hc
        refine Runs.skip ?_
        refine ⟨_, hR3, h3K, h3L, by omega, ?_, hF3⟩
        rw [h3I, bsum_succ, if_neg (by simp [hfj])]; rfl)
    (by
      intro σ' m' acc hR' hjv _ ⟨hacc, hI', hF'⟩
      exact ⟨by omega, σ', hR', by rw [hI', ← hlen]; rfl, hF'⟩)
    _ m1 1 hR1 (by simp) ⟨by omega, by simp [bsum], Frame.of_setV _ _ (by simp [IVar])⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def scanY (n : ℕ) (bv : ℕ) : Stmt :=
  let L := layout n
  L.addv vYd bv vK2 ;; L.geth vAd vYd ;; L.geta vMd aMRK vAd ;;
  .ite (L.cGt vMd vZ) (L.addv vYd vRowX vAd ;; L.geta vAd aADJ vYd ;;
    .ite (L.cGt vAd vZ) (L.setv vOK 0) .skip) .skip

def CVar (x : ℕ) : Prop := x = vK2 ∨ x = vYd ∨ x = vAd ∨ x = vMd ∨ x = vOK

theorem adj_le_one (n : ℕ) (edge : Fin n → Fin n → Bool) (u v : ℕ) : adjBit n edge u v ≤ 1 := by
  unfold adjBit; split_ifs <;> omega

theorem runs_scan (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (bv lv : ℕ)
    (hbv : bv = vLB ∨ bv = vLB2) (hlv : lv = vLL ∨ lv = vLL2)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hlY : VList n (heapList σ (σ.v bv) (σ.v lv))) (M : Finset (Fin n)) (hM : MarkRep n σ M)
    (x : Fin n) (hxV : σ.v vVd = x.val) (hxR : σ.v vRowX = x.val * n) (P : Prop) [Decidable P]
    (hOK : σ.v vOK = if P then 1 else 0) :
    Runs ((layout n).forUpA vK2 lv (scanY n bv)) m (fun m' k => k ≤ 16 * σ.v lv + 2 ∧
      ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v vOK = (if P ∧ ∀ y ∈ toFin n (heapList σ (σ.v bv) (σ.v lv)) ∩ M,
        adjBit n edge x.val y.val = 0 then 1 else 0) ∧
      Frame CVar (fun _ => False) σ σ') := by
  classical
  have hL := layout_wf n
  set L := layout n
  set l := heapList σ (σ.v bv) (σ.v lv)
  have hlen : l.length = σ.v lv := heapList_length _ _ _
  have hbvnv : bv < L.nv := by rcases hbv with rfl | rfl <;> exact nv_lt n _ (by decide)
  have hlvnv : lv < L.nv := by rcases hlv with rfl | rfl <;> exact nv_lt n _ (by decide)
  have hbvC : ¬ CVar bv := by rcases hbv with rfl | rfl <;> simp [CVar]
  have hlvC : ¬ CVar lv := by rcases hlv with rfl | rfl <;> simp [CVar]
  have hlvK : vK2 ≠ lv := by rcases hlv with rfl | rfl <;> decide
  have hlvne : ∀ c, CVar c → lv ≠ c := fun c hc e => hlvC (e ▸ hc)
  unfold scanY
  have := runs_forUpA hL vK2 lv (L.addv vYd bv vK2 ;; L.geth vAd vYd ;; L.geta vMd aMRK vAd ;;
      .ite (L.cGt vMd vZ) (L.addv vYd vRowX vAd ;; L.geta vAd aADJ vYd ;;
        .ite (L.cGt vAd vZ) (L.setv vOK 0) .skip) .skip)
    (fun j σ' acc => acc ≤ 1 + 16 * j ∧
      σ'.v vOK = (if P ∧ ∀ y ∈ toFin n (l.take j) ∩ M, adjBit n edge x.val y.val = 0
        then 1 else 0) ∧ Frame CVar (fun _ => False) σ σ')
    (fun m' acc => acc ≤ 16 * σ.v lv + 2 ∧ ∃ σ', Rel L σ' m' ∧
      σ'.v vOK = (if P ∧ ∀ y ∈ toFin n l ∩ M, adjBit n edge x.val y.val = 0 then 1 else 0) ∧
      Frame CVar (fun _ => False) σ σ')
    (σ.v lv) (writable n vK2 (by decide) (by decide)) hlvnv hlvK
    (fun j σ' acc c ⟨h1, h2, h3⟩ => ⟨h1, by simp [Function.update_of_ne (show vOK ≠ vK2 by decide), h2],
      h3.setV vK2 c (by simp [CVar])⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨hacc, hO', hF'⟩
      have hjl : j < l.length := by omega
      have hvj : l.getD j 0 < n := hlY.2 _ (by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl)
      have hlj : l.getD j 0 = σ.h (σ.v bv + j) := heapList_getD σ _ _ j (by omega)
      refine (runs_addv hL hR' (writable n vYd (by decide) (by decide)) hbvnv
        (nv_lt n vK2 (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_geth hL hR1 (writable n vAd (by decide) (by decide))
        (nv_lt n vYd (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
      have h2A : σ2.v vAd = l.getD j 0 := by
        rw [hσ2]; simp [Function.update_apply, hjv, hF'.v bv hbvC, hF'.h]
        rw [← List.getD_eq_getElem?_getD]; exact hlj.symm
      refine (runs_geta hL hR2 (writable n vMd (by decide) (by decide)) (arr_lt n aMRK (by decide))
        (nv_lt n vAd (by decide)) (by simp only [L, asize_MRK]; rw [h2A]; exact hvj)).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
      set y : Fin n := ⟨l.getD j 0, hvj⟩
      have hmark : σ3.v vMd = if y ∈ M then 1 else 0 := by
        rw [hσ3]; simp only [AState.setV_v, Function.update_self, AState.setV_a, h2A]
        rw [show σ2.a = σ'.a by rw [hσ2]; rfl, hF'.a aMRK id]; exact hM y
      have hσ3a : σ3.a = σ.a := by
        rw [hσ3]; simp only [AState.setV_a]; rw [show σ2.a = σ'.a by rw [hσ2]; rfl]; exact hF'.a_eq
      have h3Z : σ3.v vZ = 0 := by
        rw [hσ3, hσ2]; simp [Function.update_apply, hF'.v vZ (by simp [CVar]), hC.Z]
      have h3A : σ3.v vAd = l.getD j 0 := by rw [hσ3]; simp [Function.update_apply, h2A]
      have h3R : σ3.v vRowX = x.val * n := by
        rw [hσ3, hσ2]; simp [Function.update_apply, hF'.v vRowX (by simp [CVar]), hxR]
      have h3K : σ3.v vK2 = j := by rw [hσ3, hσ2]; simp [Function.update_apply, hjv]
      have h3L : σ3.v lv = σ.v lv := by
        rw [hσ3, hσ2]
        simp only [AState.setV_v]
        rw [Function.update_of_ne (hlvne vMd (by simp [CVar])),
          Function.update_of_ne (hlvne vAd (by simp [CVar])),
          Function.update_of_ne (hlvne vYd (by simp [CVar])), hNv]
      have h3O : σ3.v vOK = σ'.v vOK := by rw [hσ3, hσ2]; simp [Function.update_apply]
      have hF3 : Frame CVar (fun _ => False) σ σ3 := by
        rw [hσ3, hσ2]
        exact ((hF'.setV vYd _ (by simp [CVar])).setV vAd _ (by simp [CVar])).setV vMd _
          (by simp [CVar])
      have htake : toFin n (l.take (j + 1)) ∩ M = toFin n (l.take j) ∩ M ∪
          (if y ∈ M then {y} else ∅) := by
        rw [toFin_take_succ n l j hjl hvj]
        ext v
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        split_ifs with hyM
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr h1
          · rintro (⟨h1, h2⟩ | h1)
            · exact ⟨Or.inl h1, h2⟩
            · subst h1; exact ⟨Or.inr rfl, hyM⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact ⟨h1, h2⟩
            · subst h1; exact absurd h2 hyM
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
      apply Runs.ite
      · intro hc
        rw [cGt_eval hL hR3 (nv_lt n vMd (by decide)) (nv_lt n vZ (by decide)), h3Z, hmark] at hc
        have hyM : y ∈ M := by by_contra h; simp [h] at hc
        refine (runs_addv hL hR3 (writable n vYd (by decide) (by decide))
          (nv_lt n vRowX (by decide)) (nv_lt n vAd (by decide))).then ?_
        rintro m4 _ ⟨rfl, hR4⟩
        refine (runs_geta hL hR4 (writable n vAd (by decide) (by decide)) (arr_lt n aADJ (by decide))
          (nv_lt n vYd (by decide)) (by
            simp [L, h3R, h3A]; exact flat_lt n x.val (l.getD j 0) x.isLt hvj)).then ?_
        rintro m5 _ ⟨rfl, hR5⟩
        obtain ⟨σ5, hσ5, hR5⟩ := hR5.gen
        have h5A : σ5.v vAd = adjBit n edge x.val y.val := by
          rw [hσ5]; simp only [AState.setV_v, Function.update_self, AState.setV_a]
          rw [h3R, h3A, hσ3a]
          exact hC.adj x.val x.isLt (l.getD j 0) hvj
        have h5Z : σ5.v vZ = 0 := by rw [hσ5]; simp [Function.update_apply, h3Z]
        have h5K : σ5.v vK2 = j := by rw [hσ5]; simp [Function.update_apply, h3K]
        have h5L : σ5.v lv = σ.v lv := by
          rw [hσ5]; simp only [AState.setV_v]
          rw [Function.update_of_ne (hlvne vAd (by simp [CVar])),
            Function.update_of_ne (hlvne vYd (by simp [CVar])), h3L]
        have h5O : σ5.v vOK = σ'.v vOK := by rw [hσ5]; simp [Function.update_apply, h3O]
        have hF5 : Frame CVar (fun _ => False) σ σ5 := by
          rw [hσ5]; exact (hF3.setV vYd _ (by simp [CVar])).setV vAd _ (by simp [CVar])
        apply Runs.ite
        · intro hc2
          rw [cGt_eval hL hR5 (nv_lt n vAd (by decide)) (nv_lt n vZ (by decide)), h5Z, h5A] at hc2
          refine (runs_setv hL hR5 (writable n vOK (by decide) (by decide)) 0).mono ?_
          rintro m6 _ ⟨rfl, hR6⟩
          refine ⟨_, hR6, by simp [h5K], by simp [Function.update_of_ne (hlvne vOK (by simp [CVar])),
            h5L], by omega, ?_, hF5.setV vOK 0 (by simp [CVar])⟩
          simp only [AState.setV_v, Function.update_self]
          rw [if_neg]
          rintro ⟨_, h⟩
          have := h y (by rw [htake, if_pos hyM]; simp)
          omega
        · intro hc2
          rw [cGt_eval hL hR5 (nv_lt n vAd (by decide)) (nv_lt n vZ (by decide)), h5Z, h5A] at hc2
          refine Runs.skip ?_
          refine ⟨_, hR5, h5K, h5L, by omega, ?_, hF5⟩
          rw [h5O, hO', htake, if_pos hyM]
          have hxy : adjBit n edge x.val y.val = 0 := by omega
          congr 1
          apply propext
          constructor
          · rintro ⟨hP, h⟩; refine ⟨hP, fun z hz => ?_⟩
            rcases Finset.mem_union.1 hz with hz | hz
            · exact h z hz
            · rw [Finset.mem_singleton.1 hz]; exact hxy
          · rintro ⟨hP, h⟩; exact ⟨hP, fun z hz => h z (Finset.mem_union_left _ hz)⟩
      · intro hc
        rw [cGt_eval hL hR3 (nv_lt n vMd (by decide)) (nv_lt n vZ (by decide)), h3Z, hmark] at hc
        have hyM : y ∉ M := by intro h; simp [h] at hc
        refine Runs.skip ?_
        refine ⟨_, hR3, h3K, h3L, by omega, ?_, hF3⟩
        rw [h3O, hO', htake, if_neg hyM, Finset.union_empty])
    (by
      intro σ' m' acc hR' hjv _ ⟨hacc, hO', hF'⟩
      refine ⟨by omega, σ', hR', ?_, hF'⟩
      have : l.take (σ.v lv) = l := by rw [← hlen, List.take_length]
      rwa [this] at hO')
    σ m 0 hR rfl ⟨by omega, by
      have : toFin n (List.take 0 l) ∩ M = ∅ := by ext v; simp [toFin]
      rw [hOK, this]; simp, Frame.refl σ⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def checkStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.setv vOK 1 ;;
  L.forUpA vKd vLL2 (L.addv vXd vLB2 vKd ;; L.geth vVd vXd ;; L.geta vMd aMRK vVd ;;
    .ite (L.cGt vMd vZ)
      (L.geta vRowX aROW vVd ;; L.forUpA vK2 vLL (scanY n vLB) ;; L.forUpA vK2 vLL2 (scanY n vLB2))
      .skip)

def KVar (x : ℕ) : Prop := CVar x ∨ x = vKd ∨ x = vXd ∨ x = vVd ∨ x = vRowX

/-- The pairs checked by `checkStmt`. -/
def GoodJ (n : ℕ) (edge : Fin n → Fin n → Bool) (lS lX : List ℕ) (M : Finset (Fin n)) : Prop :=
  ∀ x ∈ toFin n lX ∩ M, (∀ y ∈ toFin n lS ∩ M, adjBit n edge x.val y.val = 0) ∧
    (∀ y ∈ toFin n lX ∩ M, adjBit n edge x.val y.val = 0)

open Classical in
theorem runs_check (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hlS : VList n (heapList σ (σ.v vLB) (σ.v vLL)))
    (hlX : VList n (heapList σ (σ.v vLB2) (σ.v vLL2)))
    (M : Finset (Fin n)) (hM : MarkRep n σ M) :
    Runs (checkStmt n) m (fun m' k =>
      k ≤ σ.v vLL2 * (16 * (σ.v vLL + σ.v vLL2) + 20) + 3 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v vOK = (if GoodJ n edge (heapList σ (σ.v vLB) (σ.v vLL))
        (heapList σ (σ.v vLB2) (σ.v vLL2)) M then 1 else 0) ∧
      Frame KVar (fun _ => False) σ σ') := by
  classical
  have hL := layout_wf n
  set L := layout n
  set lS := heapList σ (σ.v vLB) (σ.v vLL)
  set lX := heapList σ (σ.v vLB2) (σ.v vLL2)
  have hlenX : lX.length = σ.v vLL2 := heapList_length _ _ _
  set c := 16 * (σ.v vLL + σ.v vLL2) + 20
  unfold checkStmt
  refine (runs_setv hL hR (writable n vOK (by decide) (by decide)) 1).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  let G : ℕ → Prop := fun j => ∀ x ∈ toFin n (lX.take j) ∩ M,
    (∀ y ∈ toFin n lS ∩ M, adjBit n edge x.val y.val = 0) ∧
    (∀ y ∈ toFin n lX ∩ M, adjBit n edge x.val y.val = 0)
  have := runs_forUpA hL vKd vLL2 (L.addv vXd vLB2 vKd ;; L.geth vVd vXd ;; L.geta vMd aMRK vVd ;;
    .ite (L.cGt vMd vZ)
      (L.geta vRowX aROW vVd ;; L.forUpA vK2 vLL (scanY n vLB) ;; L.forUpA vK2 vLL2 (scanY n vLB2))
      .skip)
    (fun j σ' acc => acc ≤ 2 + c * j ∧ σ'.v vOK = (if G j then 1 else 0) ∧
      Frame KVar (fun _ => False) σ σ')
    (fun m' acc => acc ≤ σ.v vLL2 * c + 3 ∧ ∃ σ', Rel L σ' m' ∧
      σ'.v vOK = (if GoodJ n edge lS lX M then 1 else 0) ∧ Frame KVar (fun _ => False) σ σ')
    (σ.v vLL2) (writable n vKd (by decide) (by decide)) (nv_lt n vLL2 (by decide)) (by decide)
    (fun j σ' acc c' ⟨h1, h2, h3⟩ => ⟨h1, by simp [Function.update_of_ne (show vOK ≠ vKd by decide), h2],
      h3.setV vKd c' (by simp [KVar])⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨hacc, hO', hF'⟩
      have hjl : j < lX.length := by omega
      have hvj : lX.getD j 0 < n := hlX.2 _ (by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl)
      have hlj : lX.getD j 0 = σ.h (σ.v vLB2 + j) := heapList_getD σ _ _ j (by omega)
      set x : Fin n := ⟨lX.getD j 0, hvj⟩
      refine (runs_addv hL hR' (writable n vXd (by decide) (by decide)) (nv_lt n vLB2 (by decide))
        (nv_lt n vKd (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_geth hL hR1 (writable n vVd (by decide) (by decide))
        (nv_lt n vXd (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
      have h2V : σ2.v vVd = x.val := by
        rw [hσ2]; simp [Function.update_apply, hjv, hF'.v vLB2 (by simp [KVar, CVar]), hF'.h, x]
        rw [← List.getD_eq_getElem?_getD]; exact hlj.symm
      refine (runs_geta hL hR2 (writable n vMd (by decide) (by decide)) (arr_lt n aMRK (by decide))
        (nv_lt n vVd (by decide)) (by simp only [L, asize_MRK]; rw [h2V]; exact hvj)).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
      have hσ3a : σ3.a = σ.a := by
        rw [hσ3]; simp only [AState.setV_a]; rw [show σ2.a = σ'.a by rw [hσ2]; rfl]; exact hF'.a_eq
      have hmark : σ3.v vMd = if x ∈ M then 1 else 0 := by
        rw [hσ3]; simp only [AState.setV_v, Function.update_self, AState.setV_a, h2V]
        rw [show σ2.a = σ'.a by rw [hσ2]; rfl, hF'.a aMRK id]; exact hM x
      have hF3 : Frame KVar (fun _ => False) σ σ3 := by
        rw [hσ3, hσ2]
        exact ((hF'.setV vXd _ (by simp [KVar])).setV vVd _ (by simp [KVar])).setV vMd _
          (by simp [KVar, CVar])
      have e3 : ∀ y, ¬ KVar y → σ3.v y = σ.v y := hF3.v
      have h3Z : σ3.v vZ = 0 := by rw [e3 vZ (by simp [KVar, CVar]), hC.Z]
      have h3K : σ3.v vKd = j := by rw [hσ3, hσ2]; simp [Function.update_apply, hjv]
      have h3L : σ3.v vLL2 = σ.v vLL2 := by rw [hσ3, hσ2]; simp [Function.update_apply, hNv]
      have h3O : σ3.v vOK = σ'.v vOK := by rw [hσ3, hσ2]; simp [Function.update_apply]
      have h3V : σ3.v vVd = x.val := by rw [hσ3]; simp [Function.update_apply, h2V]
      have htake : toFin n (lX.take (j + 1)) ∩ M = toFin n (lX.take j) ∩ M ∪
          (if x ∈ M then {x} else ∅) := by
        rw [toFin_take_succ n lX j hjl hvj]
        ext v
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        split_ifs with hyM
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr h1
          · rintro (⟨h1, h2⟩ | h1)
            · exact ⟨Or.inl h1, h2⟩
            · subst h1; exact ⟨Or.inr rfl, hyM⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact ⟨h1, h2⟩
            · subst h1; exact absurd h2 hyM
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
      have hGsucc : G (j + 1) ↔ G j ∧ (x ∈ M → (∀ y ∈ toFin n lS ∩ M, adjBit n edge x.val y.val = 0) ∧
          (∀ y ∈ toFin n lX ∩ M, adjBit n edge x.val y.val = 0)) := by
        simp only [G, htake]
        constructor
        · intro h
          exact ⟨fun z hz => h z (Finset.mem_union_left _ hz),
            fun hxM => h x (by rw [if_pos hxM]; exact Finset.mem_union_right _ (Finset.mem_singleton_self x))⟩
        · rintro ⟨h1, h2⟩ z hz
          rcases Finset.mem_union.1 hz with hz | hz
          · exact h1 z hz
          · split_ifs at hz with hxM
            · rw [Finset.mem_singleton.1 hz]; exact h2 hxM
            · simp at hz
      apply Runs.ite
      · intro hc
        rw [cGt_eval hL hR3 (nv_lt n vMd (by decide)) (nv_lt n vZ (by decide)), h3Z, hmark] at hc
        have hxM : x ∈ M := by by_contra h; simp [h] at hc
        refine (runs_geta hL hR3 (writable n vRowX (by decide) (by decide)) (arr_lt n aROW (by decide))
          (nv_lt n vVd (by decide)) (by simp [L, h3V])).then ?_
        rintro m4 _ ⟨rfl, hR4⟩
        obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
        have hC4 : DPCtx n edge weight σ4 := by
          have ha : σ4.a = σ.a := by rw [hσ4]; simp [hσ3a]
          have hv : ∀ y, ¬ KVar y → σ4.v y = σ.v y := by
            intro y hy; rw [hσ4]; simp only [AState.setV_v]
            rw [Function.update_of_ne (show y ≠ vRowX from fun e => hy (by rw [e]; simp [KVar])),
              e3 y hy]
          exact ⟨by rw [hv vN (by simp [KVar, CVar]), hC.N], by rw [hv vZ (by simp [KVar, CVar]), hC.Z],
            by rw [ha]; exact hC.pow, by rw [ha]; exact hC.adj, by rw [ha]; exact hC.row,
            by rw [hσ4, hσ3, hσ2]; simp only [AState.setV_ra]; rw [hF'.ra]; exact hC.wt⟩
        have hF4 : Frame KVar (fun _ => False) σ σ4 := by
          rw [hσ4]; exact hF3.setV vRowX _ (by simp [KVar])
        have h4V : σ4.v vVd = x.val := by rw [hσ4]; simp [Function.update_apply, h3V]
        have h4R : σ4.v vRowX = x.val * n := by
          rw [hσ4]; simp only [AState.setV_v, Function.update_self, AState.setV_a]
          rw [h3V, hσ3a]; exact hC.row x.val x.isLt
        have h4M : MarkRep n σ4 M := by
          intro v; rw [hσ4]; simp only [AState.setV_a]; rw [hσ3a]; exact hM v
        have h4S : heapList σ4 (σ4.v vLB) (σ4.v vLL) = lS := by
          rw [hF4.v vLB (by simp [KVar, CVar]), hF4.v vLL (by simp [KVar, CVar])]
          unfold heapList; rw [hF4.h]; rfl
        have h4X : heapList σ4 (σ4.v vLB2) (σ4.v vLL2) = lX := by
          rw [hF4.v vLB2 (by simp [KVar, CVar]), hF4.v vLL2 (by simp [KVar, CVar])]
          unfold heapList; rw [hF4.h]; rfl
        have h4O : σ4.v vOK = if G j then 1 else 0 := by
          rw [hσ4]; simp [Function.update_apply, h3O, hO']
        refine (runs_scan n edge weight vLB vLL (Or.inl rfl) (Or.inl rfl) σ4 m4 hR4 hC4
          (by rw [h4S]; exact hlS) M h4M x h4V h4R (G j) h4O).then ?_
        rintro m5 k5 ⟨hk5, σ5, hR5, h5O, hF5⟩
        rw [h4S] at h5O
        have hC5 : DPCtx n edge weight σ5 :=
          ⟨by rw [hF5.v vN (by simp [CVar]), hC4.N], by rw [hF5.v vZ (by simp [CVar]), hC4.Z],
            by rw [hF5.a_eq]; exact hC4.pow, by rw [hF5.a_eq]; exact hC4.adj,
            by rw [hF5.a_eq]; exact hC4.row, by rw [hF5.ra]; exact hC4.wt⟩
        have h5M : MarkRep n σ5 M := by intro v; rw [hF5.a_eq]; exact h4M v
        have h5X : heapList σ5 (σ5.v vLB2) (σ5.v vLL2) = lX := by
          rw [hF5.v vLB2 (by simp [CVar]), hF5.v vLL2 (by simp [CVar])]
          unfold heapList; rw [hF5.h, ← h4X]; rfl
        refine (runs_scan n edge weight vLB2 vLL2 (Or.inr rfl) (Or.inr rfl) σ5 m5 hR5 hC5
          (by rw [h5X]; exact hlX) M h5M x (by rw [hF5.v vVd (by simp [CVar]), h4V])
          (by rw [hF5.v vRowX (by simp [CVar]), h4R]) _ h5O).mono ?_
        rintro m6 k6 ⟨hk6, σ6, hR6, h6O, hF6⟩
        rw [h5X] at h6O
        have hLL4 : σ4.v vLL = σ.v vLL := hF4.v vLL (by simp [KVar, CVar])
        have hLL24 : σ4.v vLL2 = σ.v vLL2 := hF4.v vLL2 (by simp [KVar, CVar])
        have hLL25 : σ5.v vLL2 = σ.v vLL2 := by rw [hF5.v vLL2 (by simp [CVar]), hLL24]
        refine ⟨σ6, hR6, by rw [hF6.v vKd (by simp [CVar]), hF5.v vKd (by simp [CVar]), hσ4]; simp [h3K],
          by rw [hF6.v vLL2 (by simp [CVar]), hLL25], ?_, ?_, ?_⟩
        · rw [hLL4] at hk5; rw [hLL25] at hk6
          have : c * (j + 1) = c * j + c := by ring
          have hcdef : c = 16 * (σ.v vLL + σ.v vLL2) + 20 := rfl
          omega
        · rw [h6O]
          congr 1
          apply propext
          rw [hGsucc]
          constructor
          · rintro ⟨⟨hG, h1⟩, h2⟩; exact ⟨hG, fun _ => ⟨h1, h2⟩⟩
          · rintro ⟨hG, h⟩; exact ⟨⟨hG, (h hxM).1⟩, (h hxM).2⟩
        · exact ⟨fun y hy => by
            rw [hF6.v y (fun h => hy (Or.inl h)), hF5.v y (fun h => hy (Or.inl h)), hF4.v y hy],
            fun A _ => by rw [hF6.a_eq, hF5.a_eq, hF4.a A id], by rw [hF6.h, hF5.h, hF4.h], by rw [hF6.r, hF5.r, hF4.r],
            by rw [hF6.ra, hF5.ra, hF4.ra], by rw [hF6.rh, hF5.rh, hF4.rh]⟩
      · intro hc
        rw [cGt_eval hL hR3 (nv_lt n vMd (by decide)) (nv_lt n vZ (by decide)), h3Z, hmark] at hc
        have hxM : x ∉ M := by intro h; simp [h] at hc
        refine Runs.skip ?_
        refine ⟨σ3, hR3, h3K, h3L, ?_, ?_, hF3⟩
        · have : c * (j + 1) = c * j + c := by ring
          have hcdef : c = 16 * (σ.v vLL + σ.v vLL2) + 20 := rfl
          omega
        · rw [h3O, hO']
          congr 1
          apply propext
          rw [hGsucc]
          exact ⟨fun h => ⟨h, fun h' => absurd h' hxM⟩, fun h => h.1⟩)
    (by
      intro σ' m' acc hR' hjv _ ⟨hacc, hO', hF'⟩
      refine ⟨by
        have : c * σ.v vLL2 = σ.v vLL2 * c := Nat.mul_comm _ _
        omega, σ', hR', ?_, hF'⟩
      have : lX.take (σ.v vLL2) = lX := by rw [← hlenX, List.take_length]
      rw [hO']
      have hiff : G (σ.v vLL2) ↔ GoodJ n edge lS lX M := by simp only [G, this]; rfl
      by_cases hg : GoodJ n edge lS lX M
      · rw [if_pos (hiff.2 hg), if_pos hg]
      · rw [if_neg (fun h => hg (hiff.1 h)), if_neg hg])
    _ m1 1 hR1 (by simp) ⟨by omega, by
      have : toFin n (List.take 0 lX) ∩ M = ∅ := by ext v; simp [toFin]
      simp only [AState.setV_v, Function.update_self, G, this]; simp,
      Frame.of_setV _ _ (by simp [KVar, CVar])⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

theorem getD_notMem_take (l : List ℕ) (hl : l.Nodup) (j : ℕ) (hj : j < l.length) :
    l.getD j 0 ∉ l.take j := by
  rw [List.getD_eq_getElem _ _ hj]
  intro h
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem h
  rw [List.getElem_take] at hie
  have hi' : i < j := by simp at hi; exact hi.1
  have := (List.Nodup.getElem_inj_iff hl).1 hie
  omega

def sumWStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.rzero 0 ;; L.forUpA vKd vLL2 (L.addv vXd vLB2 vKd ;; L.geth vVd vXd ;; L.geta vMd aMRK vVd ;;
    .ite (L.cGt vMd vZ) (L.rgeta 1 raWT vVd ;; L.radd 0 0 1) .skip)

def SWVar (x : ℕ) : Prop := x = vKd ∨ x = vXd ∨ x = vVd ∨ x = vMd

theorem runs_sumW (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hlX : VList n (heapList σ (σ.v vLB2) (σ.v vLL2))) (M : Finset (Fin n)) (hM : MarkRep n σ M) :
    Runs (sumWStmt n) m (fun m' k => k ≤ 14 * σ.v vLL2 + 3 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.r 0 = ∑ v ∈ toFin n (heapList σ (σ.v vLB2) (σ.v vLL2)) ∩ M, weight v ∧
      (∀ x, ¬ SWVar x → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.ra = σ.ra ∧
      σ'.rh = σ.rh ∧ ∀ x, x ≠ 0 → x ≠ 1 → σ'.r x = σ.r x) := by
  classical
  have hL := layout_wf n
  set L := layout n
  set lX := heapList σ (σ.v vLB2) (σ.v vLL2)
  have hlenX : lX.length = σ.v vLL2 := heapList_length _ _ _
  unfold sumWStmt
  refine (runs_rzero hL hR (nr_lt n 0 (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  have := runs_forUpA hL vKd vLL2 (L.addv vXd vLB2 vKd ;; L.geth vVd vXd ;; L.geta vMd aMRK vVd ;;
    .ite (L.cGt vMd vZ) (L.rgeta 1 raWT vVd ;; L.radd 0 0 1) .skip)
    (fun j σ' acc => acc ≤ 2 + 14 * j ∧
      σ'.r 0 = ∑ v ∈ toFin n (lX.take j) ∩ M, weight v ∧
      (∀ x, ¬ SWVar x → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.ra = σ.ra ∧
      σ'.rh = σ.rh ∧ ∀ x, x ≠ 0 → x ≠ 1 → σ'.r x = σ.r x)
    (fun m' acc => acc ≤ 14 * σ.v vLL2 + 3 ∧ ∃ σ', Rel L σ' m' ∧
      σ'.r 0 = ∑ v ∈ toFin n lX ∩ M, weight v ∧
      (∀ x, ¬ SWVar x → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.ra = σ.ra ∧
      σ'.rh = σ.rh ∧ ∀ x, x ≠ 0 → x ≠ 1 → σ'.r x = σ.r x)
    (σ.v vLL2) (writable n vKd (by decide) (by decide)) (nv_lt n vLL2 (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun x hx => by
      simp [Function.update_of_ne (show x ≠ vKd from fun e => hx (Or.inl e)), h3 x hx], h4⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨hacc, hS', hv', ha', hh', hra', hrh', hr'⟩
      have hjl : j < lX.length := by omega
      have hvj : lX.getD j 0 < n := hlX.2 _ (by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl)
      have hlj : lX.getD j 0 = σ.h (σ.v vLB2 + j) := heapList_getD σ _ _ j (by omega)
      set x : Fin n := ⟨lX.getD j 0, hvj⟩
      refine (runs_addv hL hR' (writable n vXd (by decide) (by decide)) (nv_lt n vLB2 (by decide))
        (nv_lt n vKd (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_geth hL hR1 (writable n vVd (by decide) (by decide))
        (nv_lt n vXd (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
      have h2V : σ2.v vVd = x.val := by
        rw [hσ2]; simp [Function.update_apply, hjv, hv' vLB2 (by simp [SWVar]), hh', x]
        rw [← List.getD_eq_getElem?_getD]; exact hlj.symm
      refine (runs_geta hL hR2 (writable n vMd (by decide) (by decide)) (arr_lt n aMRK (by decide))
        (nv_lt n vVd (by decide)) (by simp only [L, asize_MRK]; rw [h2V]; exact hvj)).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
      have hmark : σ3.v vMd = if x ∈ M then 1 else 0 := by
        rw [hσ3]; simp only [AState.setV_v, Function.update_self, AState.setV_a, h2V]
        rw [show σ2.a = σ'.a by rw [hσ2]; rfl, ha']; exact hM x
      have h3v : ∀ y, ¬ SWVar y → σ3.v y = σ.v y := by
        intro y hy; rw [hσ3, hσ2]; simp only [AState.setV_v]
        rw [Function.update_of_ne (show y ≠ vMd from fun e => hy (by simp [e, SWVar])),
          Function.update_of_ne (show y ≠ vVd from fun e => hy (by simp [e, SWVar])),
          Function.update_of_ne (show y ≠ vXd from fun e => hy (by simp [e, SWVar])), hv' y hy]
      have h3Z : σ3.v vZ = 0 := by rw [h3v vZ (by simp [SWVar]), hC.Z]
      have h3K : σ3.v vKd = j := by rw [hσ3, hσ2]; simp [Function.update_apply, hjv]
      have h3L : σ3.v vLL2 = σ.v vLL2 := by rw [hσ3, hσ2]; simp [Function.update_apply, hNv]
      have h3V : σ3.v vVd = x.val := by rw [hσ3]; simp [Function.update_apply, h2V]
      have h3a : σ3.a = σ.a := by rw [hσ3]; simp only [AState.setV_a]; rw [hσ2]; exact ha'
      have h3h : σ3.h = σ.h := by rw [hσ3, hσ2]; exact hh'
      have h3ra : σ3.ra = σ.ra := by rw [hσ3, hσ2]; exact hra'
      have h3rh : σ3.rh = σ.rh := by rw [hσ3, hσ2]; exact hrh'
      have h3r : σ3.r = σ'.r := by rw [hσ3, hσ2]; rfl
      have hxnot : x ∉ toFin n (lX.take j) := by
        simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and, x]
        exact getD_notMem_take lX hlX.1 j hjl
      have htake : toFin n (lX.take (j + 1)) ∩ M = toFin n (lX.take j) ∩ M ∪
          (if x ∈ M then {x} else ∅) := by
        rw [toFin_take_succ n lX j hjl hvj]
        ext v
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        split_ifs with hyM
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr h1
          · rintro (⟨h1, h2⟩ | h1)
            · exact ⟨Or.inl h1, h2⟩
            · subst h1; exact ⟨Or.inr rfl, hyM⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact ⟨h1, h2⟩
            · subst h1; exact absurd h2 hyM
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
      apply Runs.ite
      · intro hc
        rw [cGt_eval hL hR3 (nv_lt n vMd (by decide)) (nv_lt n vZ (by decide)), h3Z, hmark] at hc
        have hxM : x ∈ M := by by_contra h; simp [h] at hc
        refine (runs_rgeta hL hR3 (nr_lt n 1 (by decide)) (raWT_lt n) (nv_lt n vVd (by decide))
          (by simp only [L, rasize_WT]; rw [h3V]; omega)).then ?_
        rintro m4 _ ⟨rfl, hR4⟩
        refine (runs_radd hL hR4 (nr_lt n 0 (by decide)) (nr_lt n 0 (by decide))
          (nr_lt n 1 (by decide))).mono ?_
        rintro m5 _ ⟨rfl, hR5⟩
        refine ⟨_, hR5, by simp [h3K], by simp [h3L], by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [AState.setR_r, Function.update_self, AState.setR_ra]
          rw [h3V, h3r, Function.update_of_ne (by decide), hS', h3ra, hC.wt x.val x.isLt, htake,
            if_pos hxM, Finset.sum_union]
          · simp [x]
          · rw [Finset.disjoint_singleton_right]
            intro h; exact hxnot (Finset.mem_inter.1 h).1
        · intro y hy; simp [h3v y hy]
        · simp [h3a]
        · simp [h3h]
        · simp [h3ra]
        · simp [h3rh]
        · intro y h0 h1
          simp [Function.update_of_ne h0, Function.update_of_ne h1, h3r, hr' y h0 h1]
      · intro hc
        rw [cGt_eval hL hR3 (nv_lt n vMd (by decide)) (nv_lt n vZ (by decide)), h3Z, hmark] at hc
        have hxM : x ∉ M := by intro h; simp [h] at hc
        refine Runs.skip ?_
        refine ⟨σ3, hR3, h3K, h3L, by omega, ?_, h3v, h3a, h3h, h3ra, h3rh, ?_⟩
        · rw [h3r, hS', htake, if_neg hxM, Finset.union_empty]
        · intro y h0 h1; rw [h3r]; exact hr' y h0 h1)
    (by
      intro σ' m' acc hR' hjv _ ⟨hacc, hS', h3⟩
      refine ⟨by omega, σ', hR', ?_, h3⟩
      have : lX.take (σ.v vLL2) = lX := by rw [← hlenX, List.take_length]
      rw [hS', this])
    _ m1 1 hR1 (by simp) ⟨by omega, by
      have : toFin n ([] : List ℕ) ∩ M = ∅ := by ext v; simp [toFin]
      simp [this], fun x _ => rfl, rfl, rfl, rfl, rfl, fun x h0 _ => by
        simp [Function.update_of_ne h0]⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

abbrev vPA : ℕ := 65
abbrev vPB : ℕ := 66
abbrev vPN : ℕ := 67

def bmStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.addv vPN vHP vZ ;; L.addv vHP vHP vN ;;
  L.forUpA vKd vN (L.addv vXd vPA vKd ;; L.geth vAd vXd ;; L.addv vXd vPB vKd ;; L.geth vYd vXd ;;
    L.addv vAd vAd vYd ;; L.addv vXd vPN vKd ;; L.seth vXd vAd) ;;
  L.forUpA vKd vLL2 (L.addv vXd vLB2 vKd ;; L.geth vVd vXd ;; L.geta vMd aMRK vVd ;;
    .ite (L.cGt vMd vZ) (L.addv vXd vPN vVd ;; L.seth vXd vONE) .skip)

def BVar (x : ℕ) : Prop :=
  x = vPN ∨ x = vHP ∨ x = vKd ∨ x = vXd ∨ x = vAd ∨ x = vYd ∨ x = vVd ∨ x = vMd

/-- The merged bitmap values. -/
def mergeVal (n : ℕ) (h : ℕ → ℕ) (pA pB : ℕ) (J : Finset (Fin n)) (v : ℕ) : ℕ :=
  if v ∈ J.map Fin.valEmbedding then 1 else h (pA + v) + h (pB + v)

theorem runs_bm (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hA : σ.v vPA + n ≤ σ.v vHP) (hB : σ.v vPB + n ≤ σ.v vHP)
    (hlX : VList n (heapList σ (σ.v vLB2) (σ.v vLL2)))
    (hXb : σ.v vLB2 + σ.v vLL2 ≤ σ.v vHP)
    (M : Finset (Fin n)) (hM : MarkRep n σ M) :
    Runs (bmStmt n) m (fun m' k => k ≤ 15 * n + 14 * σ.v vLL2 + 8 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v vPN = σ.v vHP ∧ σ'.v vHP = σ.v vHP + n ∧
      (∀ j < σ.v vHP, σ'.h j = σ.h j) ∧
      (∀ v < n, σ'.h (σ.v vHP + v) =
        mergeVal n σ.h (σ.v vPA) (σ.v vPB) (toFin n (heapList σ (σ.v vLB2) (σ.v vLL2)) ∩ M) v) ∧
      (∀ x, ¬ BVar x → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧
      σ'.rh = σ.rh) := by
  classical
  have hL := layout_wf n
  set L := layout n
  set lX := heapList σ (σ.v vLB2) (σ.v vLL2)
  set H := σ.v vHP
  set pA := σ.v vPA
  set pB := σ.v vPB
  have hlenX : lX.length = σ.v vLL2 := heapList_length _ _ _
  unfold bmStmt
  refine (runs_addv hL hR (writable n vPN (by decide) (by decide)) (nv_lt n vHP (by decide))
    (nv_lt n vZ (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_addv hL hR1 (writable n vHP (by decide) (by decide)) (nv_lt n vHP (by decide))
    (nv_lt n vN (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have h2v : ∀ x, ¬ BVar x → σ2.v x = σ.v x := by
    intro x hx; rw [hσ2]; simp only [AState.setV_v]
    rw [Function.update_of_ne (show x ≠ vHP from fun e => hx (by simp [e, BVar])),
      Function.update_of_ne (show x ≠ vPN from fun e => hx (by simp [e, BVar]))]
  have h2PN : σ2.v vPN = H := by rw [hσ2]; simp [Function.update_apply, hC.Z, H]
  have h2HP : σ2.v vHP = H + n := by
    rw [hσ2]; simp [Function.update_apply, hC.N, H]
  have h2a : σ2.a = σ.a := by rw [hσ2]; rfl
  have h2h : σ2.h = σ.h := by rw [hσ2]; rfl
  have h2r : σ2.r = σ.r := by rw [hσ2]; rfl
  have h2ra : σ2.ra = σ.ra := by rw [hσ2]; rfl
  have h2rh : σ2.rh = σ.rh := by rw [hσ2]; rfl
  -- first loop: copy the sum of the child bitmaps
  have loop1 := runs_forUpA hL vKd vN (L.addv vXd vPA vKd ;; L.geth vAd vXd ;; L.addv vXd vPB vKd ;;
      L.geth vYd vXd ;; L.addv vAd vAd vYd ;; L.addv vXd vPN vKd ;; L.seth vXd vAd)
    (fun j σ' acc => acc ≤ 3 + 15 * j ∧ (∀ x, ¬ BVar x → σ'.v x = σ.v x) ∧ σ'.v vPN = H ∧
      σ'.v vHP = H + n ∧ (∀ i < H, σ'.h i = σ.h i) ∧
      (∀ v < j, σ'.h (H + v) = σ.h (pA + v) + σ.h (pB + v)) ∧
      σ'.a = σ.a ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    (fun m' acc => acc ≤ 15 * n + 4 ∧ ∃ σ', Rel L σ' m' ∧ (∀ x, ¬ BVar x → σ'.v x = σ.v x) ∧
      σ'.v vPN = H ∧ σ'.v vHP = H + n ∧ (∀ i < H, σ'.h i = σ.h i) ∧
      (∀ v < n, σ'.h (H + v) = σ.h (pA + v) + σ.h (pB + v)) ∧
      σ'.a = σ.a ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    n (writable n vKd (by decide) (by decide)) (nv_lt n vN (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, fun x hx => by
      simp [Function.update_of_ne (show x ≠ vKd from fun e => hx (by simp [e, BVar])), h2 x hx],
      by simp [Function.update_of_ne (show vPN ≠ vKd by decide), h3],
      by simp [Function.update_of_ne (show vHP ≠ vKd by decide), h4], h5⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨hacc, hv', hPN, hHP, hhk, hcp, ha', hr', hra', hrh'⟩
      refine (runs_addv hL hR' (writable n vXd (by decide) (by decide)) (nv_lt n vPA (by decide))
        (nv_lt n vKd (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_geth hL hR1 (writable n vAd (by decide) (by decide))
        (nv_lt n vXd (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      refine (runs_addv hL hR2 (writable n vXd (by decide) (by decide)) (nv_lt n vPB (by decide))
        (nv_lt n vKd (by decide))).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      refine (runs_geth hL hR3 (writable n vYd (by decide) (by decide))
        (nv_lt n vXd (by decide))).then ?_
      rintro m4 _ ⟨rfl, hR4⟩
      refine (runs_addv hL hR4 (writable n vAd (by decide) (by decide)) (nv_lt n vAd (by decide))
        (nv_lt n vYd (by decide))).then ?_
      rintro m5 _ ⟨rfl, hR5⟩
      refine (runs_addv hL hR5 (writable n vXd (by decide) (by decide)) (nv_lt n vPN (by decide))
        (nv_lt n vKd (by decide))).then ?_
      rintro m6 _ ⟨rfl, hR6⟩
      obtain ⟨σ6, hσ6, hR6⟩ := hR6.gen
      have hpa : σ'.v vPA = pA := hv' vPA (by simp [BVar])
      have hpb : σ'.v vPB = pB := hv' vPB (by simp [BVar])
      have h6X : σ6.v vXd = H + j := by rw [hσ6]; simp [Function.update_apply, hPN, hjv]
      have h6A : σ6.v vAd = σ.h (pA + j) + σ.h (pB + j) := by
        rw [hσ6]; simp [Function.update_apply, hpa, hpb, hjv]
        rw [hhk _ (by omega), hhk _ (by omega)]
      refine (runs_seth hL hR6 (nv_lt n vXd (by decide)) (nv_lt n vAd (by decide))).mono ?_
      rintro m7 _ ⟨rfl, hR7⟩
      have h6v : ∀ x, ¬ BVar x → σ6.v x = σ.v x := by
        intro x hx; rw [hσ6]; simp only [AState.setV_v]
        rw [Function.update_of_ne (show x ≠ vXd from fun e => hx (by simp [e, BVar])),
          Function.update_of_ne (show x ≠ vAd from fun e => hx (by simp [e, BVar])),
          Function.update_of_ne (show x ≠ vYd from fun e => hx (by simp [e, BVar])),
          Function.update_of_ne (show x ≠ vXd from fun e => hx (by simp [e, BVar])),
          Function.update_of_ne (show x ≠ vAd from fun e => hx (by simp [e, BVar])),
          Function.update_of_ne (show x ≠ vXd from fun e => hx (by simp [e, BVar])), hv' x hx]
      have h6h : σ6.h = σ'.h := by rw [hσ6]; rfl
      refine ⟨_, hR7, by rw [hσ6]; simp [Function.update_apply, hjv],
        by rw [hσ6]; simp [Function.update_apply, hNv], by omega, ?_⟩
      refine ⟨fun x hx => by simp [h6v x hx], by rw [hσ6]; simp [Function.update_apply, hPN],
        by rw [hσ6]; simp [Function.update_apply, hHP], ?_, ?_, by rw [hσ6]; simp [ha'],
        by rw [hσ6]; simp [hr'], by rw [hσ6]; simp [hra'], by rw [hσ6]; simp [hrh']⟩
      · intro i hi
        simp only [AState.setH_h, h6X]
        rw [Function.update_of_ne (by omega), h6h, hhk i hi]
      · intro v hv
        simp only [AState.setH_h, h6X, h6A]
        by_cases hvj : v = j
        · subst hvj; simp
        · rw [Function.update_of_ne (by omega), h6h, hcp v (by omega)])
    (fun σ' m' acc hR' _ _ ⟨hacc, h⟩ => ⟨by omega, σ', hR', h⟩)
    σ2 m2 2 hR2 (by rw [h2v vN (by simp [BVar]), hC.N])
    ⟨by omega, h2v, h2PN, h2HP, fun i _ => by rw [h2h], fun v hv => absurd hv (by omega),
      h2a, h2r, h2ra, h2rh⟩
  refine Runs.then loop1 ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, h3v, h3PN, h3HP, h3h, h3cp, h3a, h3r, h3ra, h3rh⟩
  have loop2 := runs_forUpA hL vKd vLL2 (L.addv vXd vLB2 vKd ;; L.geth vVd vXd ;; L.geta vMd aMRK vVd ;;
      .ite (L.cGt vMd vZ) (L.addv vXd vPN vVd ;; L.seth vXd vONE) .skip)
    (fun j σ' acc => acc ≤ 1 + 14 * j ∧ (∀ x, ¬ BVar x → σ'.v x = σ.v x) ∧ σ'.v vPN = H ∧
      σ'.v vHP = H + n ∧ (∀ i < H, σ'.h i = σ.h i) ∧
      (∀ v < n, σ'.h (H + v) = mergeVal n σ.h pA pB (toFin n (lX.take j) ∩ M) v) ∧
      σ'.a = σ.a ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    (fun m' acc => acc ≤ 14 * σ.v vLL2 + 2 ∧ ∃ σ', Rel L σ' m' ∧
      σ'.v vPN = H ∧ σ'.v vHP = H + n ∧ (∀ i < H, σ'.h i = σ.h i) ∧
      (∀ v < n, σ'.h (H + v) = mergeVal n σ.h pA pB (toFin n lX ∩ M) v) ∧
      (∀ x, ¬ BVar x → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    (σ.v vLL2) (writable n vKd (by decide) (by decide)) (nv_lt n vLL2 (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, fun x hx => by
      simp [Function.update_of_ne (show x ≠ vKd from fun e => hx (by simp [e, BVar])), h2 x hx],
      by simp [Function.update_of_ne (show vPN ≠ vKd by decide), h3],
      by simp [Function.update_of_ne (show vHP ≠ vKd by decide), h4], h5⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨hacc, hv', hPN, hHP, hhk, hmv, ha', hr', hra', hrh'⟩
      have hjl : j < lX.length := by omega
      have hvj : lX.getD j 0 < n := hlX.2 _ (by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl)
      have hlj : lX.getD j 0 = σ.h (σ.v vLB2 + j) := heapList_getD σ _ _ j (by omega)
      set x : Fin n := ⟨lX.getD j 0, hvj⟩
      refine (runs_addv hL hR' (writable n vXd (by decide) (by decide)) (nv_lt n vLB2 (by decide))
        (nv_lt n vKd (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_geth hL hR1 (writable n vVd (by decide) (by decide))
        (nv_lt n vXd (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      obtain ⟨σ2', hσ2', hR2'⟩ := hR2.gen
      have hlb : σ'.v vLB2 = σ.v vLB2 := hv' vLB2 (by simp [BVar])
      have h2V : σ2'.v vVd = x.val := by
        rw [hσ2']; simp [Function.update_apply, hjv, hlb]
        first
          | exact hlj.symm
          | (rw [hhk _ (by omega)]; exact hlj.symm)
          | (rw [← List.getD_eq_getElem?_getD]; exact hlj.symm)
          | (rw [hhk _ (by omega), ← List.getD_eq_getElem?_getD]; exact hlj.symm)
      refine (runs_geta hL hR2' (writable n vMd (by decide) (by decide)) (arr_lt n aMRK (by decide))
        (nv_lt n vVd (by decide)) (by simp only [L, asize_MRK]; rw [h2V]; exact hvj)).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      obtain ⟨σ3', hσ3', hR3'⟩ := hR3.gen
      have hmark : σ3'.v vMd = if x ∈ M then 1 else 0 := by
        rw [hσ3']; simp only [AState.setV_v, Function.update_self, AState.setV_a, h2V]
        rw [show σ2'.a = σ'.a by rw [hσ2']; rfl, ha']; exact hM x
      have h3v' : ∀ y, ¬ BVar y → σ3'.v y = σ.v y := by
        intro y hy; rw [hσ3', hσ2']; simp only [AState.setV_v]
        rw [Function.update_of_ne (show y ≠ vMd from fun e => hy (by simp [e, BVar])),
          Function.update_of_ne (show y ≠ vVd from fun e => hy (by simp [e, BVar])),
          Function.update_of_ne (show y ≠ vXd from fun e => hy (by simp [e, BVar])), hv' y hy]
      have h3Z : σ3'.v vZ = 0 := by rw [h3v' vZ (by simp [BVar]), hC.Z]
      have h3K : σ3'.v vKd = j := by rw [hσ3', hσ2']; simp [Function.update_apply, hjv]
      have h3L : σ3'.v vLL2 = σ.v vLL2 := by rw [hσ3', hσ2']; simp [Function.update_apply, hNv]
      have h3PN : σ3'.v vPN = H := by rw [hσ3', hσ2']; simp [Function.update_apply, hPN]
      have h3HP : σ3'.v vHP = H + n := by rw [hσ3', hσ2']; simp [Function.update_apply, hHP]
      have h3V : σ3'.v vVd = x.val := by rw [hσ3']; simp [Function.update_apply, h2V]
      have h3h : σ3'.h = σ'.h := by rw [hσ3', hσ2']; rfl
      have h3a : σ3'.a = σ.a := by rw [hσ3']; simp only [AState.setV_a]; rw [hσ2']; exact ha'
      have h3r : σ3'.r = σ.r := by rw [hσ3', hσ2']; exact hr'
      have h3ra : σ3'.ra = σ.ra := by rw [hσ3', hσ2']; exact hra'
      have h3rh : σ3'.rh = σ.rh := by rw [hσ3', hσ2']; exact hrh'
      have hxnot : x ∉ toFin n (lX.take j) := by
        simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and, x]
        exact getD_notMem_take lX hlX.1 j hjl
      have htake : toFin n (lX.take (j + 1)) ∩ M = toFin n (lX.take j) ∩ M ∪
          (if x ∈ M then {x} else ∅) := by
        rw [toFin_take_succ n lX j hjl hvj]
        ext v
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
        split_ifs with hyM
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr h1
          · rintro (⟨h1, h2⟩ | h1)
            · exact ⟨Or.inl h1, h2⟩
            · subst h1; exact ⟨Or.inr rfl, hyM⟩
        · simp only [Finset.notMem_empty, or_false]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact ⟨h1, h2⟩
            · subst h1; exact absurd h2 hyM
          · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
      have hmv_succ : ∀ v < n, mergeVal n σ.h pA pB (toFin n (lX.take (j + 1)) ∩ M) v =
          if v = x.val ∧ x ∈ M then 1 else mergeVal n σ.h pA pB (toFin n (lX.take j) ∩ M) v := by
        intro v hv
        have L1 : v ∈ (toFin n (lX.take (j + 1)) ∩ M).map Fin.valEmbedding ↔
            (v = x.val ∧ x ∈ M) ∨ v ∈ (toFin n (lX.take j) ∩ M).map Fin.valEmbedding := by
          rw [htake]
          simp only [Finset.mem_map, Finset.mem_union, Fin.valEmbedding_apply]
          constructor
          · rintro ⟨a, h1 | h1, h2⟩
            · exact Or.inr ⟨a, h1, h2⟩
            · split_ifs at h1 with hxM
              · rw [Finset.mem_singleton] at h1; subst h1; exact Or.inl ⟨h2.symm, hxM⟩
              · simp at h1
          · rintro (⟨h1, h2⟩ | ⟨a, h1, h3⟩)
            · exact ⟨x, Or.inr (by rw [if_pos h2]; exact Finset.mem_singleton_self x), h1.symm⟩
            · exact ⟨a, Or.inl h1, h3⟩
        unfold mergeVal
        by_cases hA : v = x.val ∧ x ∈ M
        · rw [if_pos (L1.2 (Or.inl hA)), if_pos hA]
        · by_cases hB : v ∈ (toFin n (lX.take j) ∩ M).map Fin.valEmbedding
          · rw [if_pos (L1.2 (Or.inr hB)), if_neg hA, if_pos hB]
          · rw [if_neg (fun h => (L1.1 h).elim hA hB), if_neg hA, if_neg hB]
      apply Runs.ite
      · intro hc
        rw [cGt_eval hL hR3' (nv_lt n vMd (by decide)) (nv_lt n vZ (by decide)), h3Z, hmark] at hc
        have hxM : x ∈ M := by by_contra h; simp [h] at hc
        refine (runs_addv hL hR3' (writable n vXd (by decide) (by decide)) (nv_lt n vPN (by decide))
          (nv_lt n vVd (by decide))).then ?_
        rintro m4 _ ⟨rfl, hR4⟩
        refine (runs_seth hL hR4 (nv_lt n vXd (by decide)) (nv_lt n vONE (by decide))).mono ?_
        rintro m5 _ ⟨rfl, hR5⟩
        have hone : σ3'.v vONE = 1 := by have := hR3'.one; simpa [L, layout] using this
        refine ⟨_, hR5, by simp [h3K], by simp [h3L], by omega, ?_⟩
        refine ⟨fun y hy => by
            simp [Function.update_of_ne (show y ≠ vXd from fun e => hy (by simp [e, BVar])), h3v' y hy],
          by simp [h3PN], by simp [h3HP], ?_, ?_, by simp [h3a], by simp [h3r], by simp [h3ra],
          by simp [h3rh]⟩
        · intro i hi
          simp only [AState.setH_h, AState.setV_v, Function.update_self, AState.setV_h]
          rw [h3PN, h3V, Function.update_of_ne (by omega), h3h, hhk i hi]
        · intro v hv
          simp only [AState.setH_h, AState.setV_v, Function.update_self, AState.setV_h]
          rw [h3PN, h3V, hmv_succ v hv]
          by_cases hvx : v = x.val
          · subst hvx; simp [Function.update_apply, hone, hxM]
          · rw [Function.update_of_ne (by omega), h3h, hmv v hv, if_neg (fun h => hvx h.1)]
      · intro hc
        rw [cGt_eval hL hR3' (nv_lt n vMd (by decide)) (nv_lt n vZ (by decide)), h3Z, hmark] at hc
        have hxM : x ∉ M := by intro h; simp [h] at hc
        refine Runs.skip ?_
        refine ⟨σ3', hR3', h3K, h3L, by omega, h3v', h3PN, h3HP, fun i hi => by rw [h3h, hhk i hi],
          fun v hv => by rw [h3h, hmv v hv, hmv_succ v hv, if_neg (fun h => hxM h.2)],
          h3a, h3r, h3ra, h3rh⟩)
    (fun σ' m' acc hR' _ _ ⟨hacc, h1, h2, h3, h4, h5, h6⟩ => ⟨by omega, σ', hR', h2, h3, h4,
      by have : lX.take (σ.v vLL2) = lX := by rw [← hlenX, List.take_length]
         rw [this] at h5; exact h5, h1, h6⟩)
    σ3 m3 0 hR3 (by rw [h3v vLL2 (by simp [BVar])])
    ⟨by omega, h3v, h3PN, h3HP, h3h, fun v hv => by
      rw [h3cp v hv]; unfold mergeVal
      have : toFin n (List.take 0 lX) ∩ M = ∅ := by ext v; simp [toFin]
      rw [this, if_neg (by simp)], h3a, h3r, h3ra, h3rh⟩
  refine loop2.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL
end


