-- Prove2me | Definitions.hex_b1.hex_dc.Def_WSTreewidthMWIS_5_Assembly
-- name    : WSTreewidthMWIS_5_Assembly
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:29:33.487713+00:00
-- url     : https://prove2.me/theorems/b1dc0d03-0e2e-4c77-a131-c80b790ba8de
-- title:
--   Dynamic programming at the nodes and the complete treewidth MWIS solver
-- statement:
--   Library module (part 5 of 5). It contains the RAM implementation of the dynamic program at internal and leaf nodes of the decomposition, which runs in time $2^{O(w)}$ per node, and the driver that combines all phases.
--
--   The final theorem `WSL.Solver.final` states that one fixed RAM program, run on any graph with $n$ vertices of tree-width at most $w$ and real weights, halts within $10^8\cdot 2^{8w}(n+1)^2$ steps. At halt it outputs the indicator vector of a maximum-weight independent set. This is exactly the statement of `WilliamsonShmoys.treewidth_mwis_ram_solver`.
--
--   **Formalization Note.** Sorry-free. The explicit constants are $C=10^8$ and $d=8$.
-- source:
--   Williamson & Shmoys, The Design of Approximation Algorithms (Cambridge Univ. Press, 2011), Section 10.2 (Baker's technique; dynamic programming over tree decompositions of bounded treewidth), and Robertson & Seymour, Graph Minors II (J. Algorithms 7, 1986) for balanced separators of graphs of bounded tree-width.

import Definitions.hex_b3.hex_55.Def_WSTreewidthMWIS_4_SepBuild

-- ===== from Solutions/WS/DPNode.lean =====
section
/-! # One node of the dynamic program -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

abbrev dJN : ℕ := 80
abbrev dCA : ℕ := 68
abbrev dCB : ℕ := 69
abbrev dTVA : ℕ := 70
abbrev dTSA : ℕ := 71
abbrev dTVB : ℕ := 72
abbrev dTSB : ℕ := 73
abbrev dSLA : ℕ := 74
abbrev dSLLA : ℕ := 75
abbrev dSLB : ℕ := 76
abbrev dSLLB : ℕ := 77
abbrev dPW : ℕ := 78
abbrev dPWX : ℕ := 83
abbrev dTVJ : ℕ := 85
abbrev dTSJ : ℕ := 86
abbrev dTI : ℕ := 87
abbrev dSI : ℕ := 88
abbrev dFND : ℕ := 89
abbrev dBS : ℕ := 90
abbrev dBA : ℕ := 91
abbrev dBB : ℕ := 92
abbrev dIA : ℕ := 93
abbrev dIB : ℕ := 94
abbrev dSB0 : ℕ := 95
abbrev dSL0 : ℕ := 96

/-- `x := y` -/
def _root_.WSL.Layout.movv (L : Layout) (x y : ℕ) : Stmt := L.addv x y vZ

theorem runs_movv {n : ℕ} {σ : AState} {m : Mem} (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    {x y : ℕ} (hx : (layout n).Writable x) (hy : y < (layout n).nv) :
    Runs ((layout n).movv x y) m (fun m' k => k = 1 ∧ Rel (layout n) (σ.setV x (σ.v y)) m') := by
  have := runs_addv (layout_wf n) hR hx hy (nv_lt n vZ (by decide)) (y := y) (z := vZ)
  rw [hZ, Nat.add_zero] at this
  exact this

theorem bsum_congr (f g : ℕ → Bool) (j : ℕ) (h : ∀ k < j, f k = g k) : bsum f j = bsum g j := by
  unfold bsum
  apply Finset.sum_congr rfl
  intro k hk
  rw [h k (Finset.mem_range.1 hk)]

theorem idxOf_inter (n : ℕ) (l : List ℕ) (T : Finset (Fin n)) :
    idxOf n l (T ∩ toFin n l) = idxOf n l T := by
  unfold idxOf
  apply bsum_congr
  intro k hk
  congr 1
  apply propext
  constructor
  · rintro ⟨v, hv, hve⟩; exact ⟨v, (Finset.mem_inter.1 hv).1, hve⟩
  · rintro ⟨v, hv, hve⟩
    refine ⟨v, Finset.mem_inter.2 ⟨hv, ?_⟩, hve⟩
    simp only [toFin, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hve, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def updStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.rzero 4 ;; L.radd 4 4 0 ;; L.movv dBS dSI ;; L.movv dBA dIA ;; L.movv dBB dIB ;; L.setv dFND 1

def candA (n : ℕ) : Stmt :=
  let L := layout n
  L.movv dSB0 vLB ;; L.movv dSL0 vLL ;;
  L.movv vLB dSLA ;; L.movv vLL dSLLA ;; idxStmt n ;; L.movv dIA vIdx ;;
  L.movv vLB dSLB ;; L.movv vLL dSLLB ;; idxStmt n ;; L.movv dIB vIdx ;;
  L.movv vLB dSB0 ;; L.movv vLL dSL0

def candB (n : ℕ) : Stmt :=
  let L := layout n
  sumWStmt n ;;
  L.addv vXd dTVA dIA ;; L.rgeth 2 vXd ;; L.radd 0 0 2 ;;
  L.addv vXd dTVB dIB ;; L.rgeth 2 vXd ;; L.radd 0 0 2

def candC (n : ℕ) : Stmt :=
  let L := layout n
  .ite (L.cGt dFND vZ) (.ite (L.cRGt 0 4) (updStmt n) .skip) (updStmt n)

def candStmt (n : ℕ) : Stmt := candA n ;; candB n ;; candC n

/-- Variables the candidate step may change. -/
def CandVar (x : ℕ) : Prop :=
  IVar x ∨ SWVar x ∨ x = dSB0 ∨ x = dSL0 ∨ x = dIA ∨ x = dIB ∨ x = vXd ∨ x = dBS ∨ x = dBA ∨
    x = dBB ∨ x = dFND

theorem runs_upd (n : ℕ) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0) :
    Runs (updStmt n) m (fun m' k => k = 6 ∧ Rel (layout n)
      ((((((σ.setR 4 0).setR 4 (0 + σ.r 0)).setV dBS (σ.v dSI)).setV dBA (σ.v dIA)).setV
        dBB (σ.v dIB)).setV dFND 1) m') := by
  have hL := layout_wf n
  unfold updStmt
  refine (runs_rzero hL hR (nr_lt n 4 (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_radd hL hR1 (nr_lt n 4 (by decide)) (nr_lt n 4 (by decide))
    (nr_lt n 0 (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_movv hR2 (by simp [hZ]) (writable n dBS (by decide) (by decide))
    (nv_lt n dSI (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_movv hR3 (by simp [hZ]) (writable n dBA (by decide) (by decide))
    (nv_lt n dIA (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_movv hR4 (by simp [hZ]) (writable n dBB (by decide) (by decide))
    (nv_lt n dIB (by decide))).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine (runs_setv hL hR5 (writable n dFND (by decide) (by decide)) 1).mono ?_
  rintro m6 _ ⟨rfl, hR6⟩
  refine ⟨by omega, ?_⟩
  simpa [AState.setV, AState.setR] using hR6

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

theorem heapList_of_h {σ σ' : AState} (h : σ'.h = σ.h) (b l : ℕ) :
    heapList σ' b l = heapList σ b l := by unfold heapList; rw [h]

theorem DPCtx.frame {n : ℕ} {edge : Fin n → Fin n → Bool} {weight : Fin n → ℝ} {σ σ' : AState}
    (hC : DPCtx n edge weight σ) (hN : σ'.v vN = σ.v vN) (hZ : σ'.v vZ = σ.v vZ)
    (ha : σ'.a = σ.a) (hra : σ'.ra = σ.ra) : DPCtx n edge weight σ' :=
  ⟨by rw [hN, hC.N], by rw [hZ, hC.Z], by rw [ha]; exact hC.pow, by rw [ha]; exact hC.adj,
    by rw [ha]; exact hC.row, by rw [hra]; exact hC.wt⟩

set_option maxHeartbeats 1000000 in
theorem runs_candA (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hlA : VList n (heapList σ (σ.v dSLA) (σ.v dSLLA)))
    (hlB : VList n (heapList σ (σ.v dSLB) (σ.v dSLLB)))
    (M : Finset (Fin n)) (hM : MarkRep n σ M) :
    Runs (candA n) m (fun m' k => k ≤ 14 * (σ.v dSLLA + σ.v dSLLB) + 18 ∧
      ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v dIA = idxOf n (heapList σ (σ.v dSLA) (σ.v dSLLA)) M ∧
      σ'.v dIB = idxOf n (heapList σ (σ.v dSLB) (σ.v dSLLB)) M ∧
      (∀ x, ¬ IVar x → x ≠ dIA → x ≠ dIB → x ≠ dSB0 → x ≠ dSL0 → σ'.v x = σ.v x) ∧
      σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  classical
  have hL := layout_wf n
  set L := layout n
  set lA := heapList σ (σ.v dSLA) (σ.v dSLLA)
  set lB := heapList σ (σ.v dSLB) (σ.v dSLLB)
  have hZ := hC.Z
  unfold candA
  -- save the S list and load the A list
  refine (runs_movv hR hZ (writable n dSB0 (by decide) (by decide)) (nv_lt n vLB (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_movv hR1 (by simp [hZ]) (writable n dSL0 (by decide) (by decide))
    (nv_lt n vLL (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_movv hR2 (by simp [hZ]) (writable n vLB (by decide) (by decide))
    (nv_lt n dSLA (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_movv hR3 (by simp [hZ]) (writable n vLL (by decide) (by decide))
    (nv_lt n dSLLA (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
  have h4v : ∀ x, x ≠ dSB0 → x ≠ dSL0 → x ≠ vLB → x ≠ vLL → σ4.v x = σ.v x := by
    intro x h1 h2 h3 h4; rw [hσ4]; simp [Function.update_apply, h1, h2, h3, h4]
  have h4a : σ4.a = σ.a := by rw [hσ4]; rfl
  have h4h : σ4.h = σ.h := by rw [hσ4]; rfl
  have h4ra : σ4.ra = σ.ra := by rw [hσ4]; rfl
  have h4rh : σ4.rh = σ.rh := by rw [hσ4]; rfl
  have h4r : σ4.r = σ.r := by rw [hσ4]; rfl
  have h4LB : σ4.v vLB = σ.v dSLA := by rw [hσ4]; simp [Function.update_apply]
  have h4LL : σ4.v vLL = σ.v dSLLA := by rw [hσ4]; simp [Function.update_apply]
  have h4SB0 : σ4.v dSB0 = σ.v vLB := by rw [hσ4]; simp [Function.update_apply]
  have h4SL0 : σ4.v dSL0 = σ.v vLL := by rw [hσ4]; simp [Function.update_apply]
  have hC4 : DPCtx n edge weight σ4 := hC.frame (h4v vN (by decide) (by decide) (by decide)
    (by decide)) (h4v vZ (by decide) (by decide) (by decide) (by decide)) h4a h4ra
  have hM4 : MarkRep n σ4 M := by intro v; rw [h4a]; exact hM v
  have hl4 : heapList σ4 (σ4.v vLB) (σ4.v vLL) = lA := by
    rw [h4LB, h4LL, heapList_of_h h4h]
  refine (runs_idx n edge weight σ4 m4 hR4 hC4 (by rw [hl4]; exact hlA) M hM4).then ?_
  rintro m5 k5 ⟨hk5, σ5, hR5, h5I, hF5⟩
  rw [hl4] at h5I
  have h5v : ∀ x, ¬ IVar x → σ5.v x = σ4.v x := hF5.v
  refine (runs_movv hR5 (by rw [h5v vZ (by simp [IVar, SMVar]), h4v vZ (by decide) (by decide)
    (by decide) (by decide), hZ]) (writable n dIA (by decide) (by decide))
    (nv_lt n vIdx (by decide))).then ?_
  rintro m6 _ ⟨rfl, hR6⟩
  refine (runs_movv hR6 (by simp [h5v vZ (by simp [IVar, SMVar]), h4v vZ (by decide) (by decide)
    (by decide) (by decide), hZ]) (writable n vLB (by decide) (by decide))
    (nv_lt n dSLB (by decide))).then ?_
  rintro m7 _ ⟨rfl, hR7⟩
  refine (runs_movv hR7 (by simp [h5v vZ (by simp [IVar, SMVar]), h4v vZ (by decide) (by decide)
    (by decide) (by decide), hZ]) (writable n vLL (by decide) (by decide))
    (nv_lt n dSLLB (by decide))).then ?_
  rintro m8 _ ⟨rfl, hR8⟩
  obtain ⟨σ8, hσ8, hR8⟩ := hR8.gen
  have h8v : ∀ x, ¬ IVar x → x ≠ dIA → x ≠ vLB → x ≠ vLL → σ8.v x = σ4.v x := by
    intro x h1 h2 h3 h4; rw [hσ8]; simp [Function.update_apply, h2, h3, h4, h5v x h1]
  have h8a : σ8.a = σ.a := by rw [hσ8]; simp only [AState.setV_a]; rw [hF5.a_eq, h4a]
  have h8h : σ8.h = σ.h := by rw [hσ8]; simp only [AState.setV_h]; rw [hF5.h, h4h]
  have h8ra : σ8.ra = σ.ra := by rw [hσ8]; simp only [AState.setV_ra]; rw [hF5.ra, h4ra]
  have h8rh : σ8.rh = σ.rh := by rw [hσ8]; simp only [AState.setV_rh]; rw [hF5.rh, h4rh]
  have h8r : σ8.r = σ.r := by rw [hσ8]; simp only [AState.setV_r]; rw [hF5.r, h4r]
  have h8IA : σ8.v dIA = idxOf n lA M := by
    rw [hσ8]; simp [Function.update_apply, h5I]
  have h8LB : σ8.v vLB = σ.v dSLB := by
    rw [hσ8]; simp [Function.update_apply]
    rw [h5v dSLB (by simp [IVar, SMVar]), h4v dSLB (by decide) (by decide) (by decide) (by decide)]
  have h8LL : σ8.v vLL = σ.v dSLLB := by
    rw [hσ8]; simp [Function.update_apply]
    rw [h5v dSLLB (by simp [IVar, SMVar]), h4v dSLLB (by decide) (by decide) (by decide) (by decide)]
  have hC8 : DPCtx n edge weight σ8 := hC.frame (by rw [h8v vN (by simp [IVar, SMVar]) (by decide)
    (by decide) (by decide), h4v vN (by decide) (by decide) (by decide) (by decide)])
    (by rw [h8v vZ (by simp [IVar, SMVar]) (by decide) (by decide) (by decide),
      h4v vZ (by decide) (by decide) (by decide) (by decide)]) h8a h8ra
  have hM8 : MarkRep n σ8 M := by intro v; rw [h8a]; exact hM v
  have hl8 : heapList σ8 (σ8.v vLB) (σ8.v vLL) = lB := by rw [h8LB, h8LL, heapList_of_h h8h]
  refine (runs_idx n edge weight σ8 m8 hR8 hC8 (by rw [hl8]; exact hlB) M hM8).then ?_
  rintro m9 k9 ⟨hk9, σ9, hR9, h9I, hF9⟩
  rw [hl8] at h9I
  have h9v : ∀ x, ¬ IVar x → σ9.v x = σ8.v x := hF9.v
  have hZ9 : σ9.v vZ = 0 := by
    rw [h9v vZ (by simp [IVar, SMVar]), h8v vZ (by simp [IVar, SMVar]) (by decide) (by decide)
      (by decide), h4v vZ (by decide) (by decide) (by decide) (by decide), hZ]
  refine (runs_movv hR9 hZ9 (writable n dIB (by decide) (by decide))
    (nv_lt n vIdx (by decide))).then ?_
  rintro m10 _ ⟨rfl, hR10⟩
  refine (runs_movv hR10 (by simp [hZ9]) (writable n vLB (by decide) (by decide))
    (nv_lt n dSB0 (by decide))).then ?_
  rintro m11 _ ⟨rfl, hR11⟩
  refine (runs_movv hR11 (by simp [hZ9]) (writable n vLL (by decide) (by decide))
    (nv_lt n dSL0 (by decide))).mono ?_
  rintro m12 _ ⟨rfl, hR12⟩
  obtain ⟨σ12, hσ12, hR12⟩ := hR12.gen
  have h12v : ∀ x, ¬ IVar x → x ≠ dIA → x ≠ dIB → x ≠ vLB → x ≠ vLL → x ≠ dSB0 → x ≠ dSL0 →
      σ12.v x = σ.v x := by
    intro x h1 h2 h3 h4 h5 h6 h7
    rw [hσ12]; simp only [AState.setV_v]
    rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3, h9v x h1,
      h8v x h1 h2 h4 h5, h4v x h6 h7 h4 h5]
  have h12a : σ12.a = σ.a := by rw [hσ12]; simp only [AState.setV_a]; rw [hF9.a_eq, h8a]
  have h12h : σ12.h = σ.h := by rw [hσ12]; simp only [AState.setV_h]; rw [hF9.h, h8h]
  have h12ra : σ12.ra = σ.ra := by rw [hσ12]; simp only [AState.setV_ra]; rw [hF9.ra, h8ra]
  have h12rh : σ12.rh = σ.rh := by rw [hσ12]; simp only [AState.setV_rh]; rw [hF9.rh, h8rh]
  have h12r : σ12.r = σ.r := by rw [hσ12]; simp only [AState.setV_r]; rw [hF9.r, h8r]
  have h12IA : σ12.v dIA = idxOf n lA M := by
    rw [hσ12]; simp [Function.update_apply]; rw [h9v dIA (by simp [IVar, SMVar]), h8IA]
  have h12IB : σ12.v dIB = idxOf n lB M := by
    rw [hσ12]; simp [Function.update_apply, h9I]
  have h12LB : σ12.v vLB = σ.v vLB := by
    rw [hσ12]; simp [Function.update_apply]
    rw [h9v dSB0 (by simp [IVar, SMVar]), h8v dSB0 (by simp [IVar, SMVar]) (by decide) (by decide)
      (by decide), h4SB0]
  have h12LL : σ12.v vLL = σ.v vLL := by
    rw [hσ12]; simp [Function.update_apply]
    rw [h9v dSL0 (by simp [IVar, SMVar]), h8v dSL0 (by simp [IVar, SMVar]) (by decide) (by decide)
      (by decide), h4SL0]
  refine ⟨by rw [h4LL] at hk5; rw [h8LL] at hk9; omega, σ12, hR12, h12IA, h12IB, ?_, h12a, h12h,
    h12r, h12ra, h12rh⟩
  intro x h1 h2 h3 h4 h5
  by_cases e1 : x = vLB
  · subst e1; exact h12LB
  by_cases e2 : x = vLL
  · subst e2; exact h12LL
  exact h12v x h1 h2 h3 e1 e2 h4 h5

theorem runs_candB (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hlX : VList n (heapList σ (σ.v vLB2) (σ.v vLL2))) (M : Finset (Fin n)) (hM : MarkRep n σ M) :
    Runs (candB n) m (fun m' k => k ≤ 14 * σ.v vLL2 + 11 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.r 0 = ∑ v ∈ toFin n (heapList σ (σ.v vLB2) (σ.v vLL2)) ∩ M, weight v +
        σ.rh (σ.v dTVA + σ.v dIA) + σ.rh (σ.v dTVB + σ.v dIB) ∧
      (∀ x, ¬ SWVar x → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.ra = σ.ra ∧
      σ'.rh = σ.rh ∧ ∀ x, x ≠ 0 → x ≠ 1 → x ≠ 2 → σ'.r x = σ.r x) := by
  have hL := layout_wf n
  unfold candB
  refine (runs_sumW n edge weight σ m hR hC hlX M hM).then ?_
  rintro m13 k13 ⟨hk13, σ13, hR13, h13S, h13v, h13a, h13h, h13ra, h13rh, h13r⟩
  refine (runs_addv hL hR13 (writable n vXd (by decide) (by decide)) (nv_lt n dTVA (by decide))
    (nv_lt n dIA (by decide))).then ?_
  rintro m14 _ ⟨rfl, hR14⟩
  refine (runs_rgeth hL hR14 (nr_lt n 2 (by decide)) (nv_lt n vXd (by decide))).then ?_
  rintro m15 _ ⟨rfl, hR15⟩
  refine (runs_radd hL hR15 (nr_lt n 0 (by decide)) (nr_lt n 0 (by decide))
    (nr_lt n 2 (by decide))).then ?_
  rintro m16 _ ⟨rfl, hR16⟩
  refine (runs_addv hL hR16 (writable n vXd (by decide) (by decide)) (nv_lt n dTVB (by decide))
    (nv_lt n dIB (by decide))).then ?_
  rintro m17 _ ⟨rfl, hR17⟩
  refine (runs_rgeth hL hR17 (nr_lt n 2 (by decide)) (nv_lt n vXd (by decide))).then ?_
  rintro m18 _ ⟨rfl, hR18⟩
  refine (runs_radd hL hR18 (nr_lt n 0 (by decide)) (nr_lt n 0 (by decide))
    (nr_lt n 2 (by decide))).mono ?_
  rintro m19 _ ⟨rfl, hR19⟩
  obtain ⟨σ19, hσ19, hR19⟩ := hR19.gen
  have eA : σ13.v dTVA = σ.v dTVA := h13v dTVA (by simp [SWVar])
  have eB : σ13.v dTVB = σ.v dTVB := h13v dTVB (by simp [SWVar])
  have eIA : σ13.v dIA = σ.v dIA := h13v dIA (by simp [SWVar])
  have eIB : σ13.v dIB = σ.v dIB := h13v dIB (by simp [SWVar])
  refine ⟨by omega, σ19, hR19, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hσ19]
    simp [Function.update_apply, h13S, h13rh, eA, eB, eIA, eIB]
  · intro x hx
    rw [hσ19]
    simp [Function.update_apply, show x ≠ vXd from fun e => hx (by simp [e, SWVar]), h13v x hx]
  · rw [hσ19]; simp [h13a]
  · rw [hσ19]; simp [h13h]
  · rw [hσ19]; simp [h13ra]
  · rw [hσ19]; simp [h13rh]
  · intro x h0 h1 h2
    rw [hσ19]; simp [Function.update_apply, h0, h1, h2, h13r x h0 h1]

theorem runs_candC (n : ℕ) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hF : σ.v dFND ≤ 1) :
    Runs (candC n) m (fun m' k => k ≤ 10 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      (if σ.v dFND = 0 ∨ σ.r 4 < σ.r 0 then
         σ'.r 4 = σ.r 0 ∧ σ'.v dBS = σ.v dSI ∧ σ'.v dBA = σ.v dIA ∧ σ'.v dBB = σ.v dIB ∧
           σ'.v dFND = 1
       else σ'.r 4 = σ.r 4 ∧ σ'.v dBS = σ.v dBS ∧ σ'.v dBA = σ.v dBA ∧ σ'.v dBB = σ.v dBB ∧
           σ'.v dFND = σ.v dFND) ∧
      (∀ x, x ≠ dBS → x ≠ dBA → x ≠ dBB → x ≠ dFND → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧
      σ'.h = σ.h ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  unfold candC
  have post_upd : ∀ m', Rel (layout n) ((((((σ.setR 4 0).setR 4 (0 + σ.r 0)).setV dBS (σ.v dSI)).setV
      dBA (σ.v dIA)).setV dBB (σ.v dIB)).setV dFND 1) m' →
      ∃ σ', Rel (layout n) σ' m' ∧ (σ'.r 4 = σ.r 0 ∧ σ'.v dBS = σ.v dSI ∧ σ'.v dBA = σ.v dIA ∧
        σ'.v dBB = σ.v dIB ∧ σ'.v dFND = 1) ∧
      (∀ x, x ≠ dBS → x ≠ dBA → x ≠ dBB → x ≠ dFND → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧
      σ'.h = σ.h ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh := by
    intro m' hR'
    refine ⟨_, hR', ⟨by simp, by simp, by simp, by simp, by simp⟩, ?_, by simp, by simp, by simp, by simp⟩
    intro x h1 h2 h3 h4
    simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4]
  apply Runs.ite
  · intro hc
    rw [cGt_eval hL hR (nv_lt n dFND (by decide)) (nv_lt n vZ (by decide)), hZ] at hc
    apply Runs.ite
    · intro hc2
      rw [cRGt_eval hL hR (nr_lt n 0 (by decide)) (nr_lt n 4 (by decide))] at hc2
      refine (runs_upd n σ m hR hZ).mono ?_
      rintro m' _ ⟨rfl, hR'⟩
      obtain ⟨σ', h1, h2, h3, h4⟩ := post_upd m' hR'
      exact ⟨by omega, σ', h1, by rw [if_pos (Or.inr hc2)]; exact h2, h3, h4⟩
    · intro hc2
      rw [cRGt_eval hL hR (nr_lt n 0 (by decide)) (nr_lt n 4 (by decide))] at hc2
      refine Runs.skip ?_
      refine ⟨by omega, σ, hR, ?_, fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl⟩
      rw [if_neg (by rintro (h | h) <;> [omega; exact hc2 h])]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro hc
    rw [cGt_eval hL hR (nv_lt n dFND (by decide)) (nv_lt n vZ (by decide)), hZ] at hc
    refine (runs_upd n σ m hR hZ).mono ?_
    rintro m' _ ⟨rfl, hR'⟩
    obtain ⟨σ', h1, h2, h3, h4⟩ := post_upd m' hR'
    exact ⟨by omega, σ', h1, by rw [if_pos (Or.inl (by omega))]; exact h2, h3, h4⟩

theorem DPCtx.frame' {n : ℕ} {edge : Fin n → Fin n → Bool} {weight : Fin n → ℝ} {σ σ' : AState}
    (hC : DPCtx n edge weight σ) (hN : σ'.v vN = σ.v vN) (hZ : σ'.v vZ = σ.v vZ)
    (ha : ∀ A, A ≠ aMRK → σ'.a A = σ.a A) (hra : σ'.ra = σ.ra) : DPCtx n edge weight σ' :=
  ⟨by rw [hN, hC.N], by rw [hZ, hC.Z], by rw [ha aPOW2 (by decide)]; exact hC.pow,
    by rw [ha aADJ (by decide)]; exact hC.adj, by rw [ha aROW (by decide)]; exact hC.row,
    by rw [hra]; exact hC.wt⟩

theorem runs_cand (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hlX : VList n (heapList σ (σ.v vLB2) (σ.v vLL2)))
    (hlA : VList n (heapList σ (σ.v dSLA) (σ.v dSLLA)))
    (hlB : VList n (heapList σ (σ.v dSLB) (σ.v dSLLB)))
    (M : Finset (Fin n)) (hM : MarkRep n σ M) (hF : σ.v dFND ≤ 1) :
    Runs (candStmt n) m (fun m' k => k ≤ 14 * (σ.v dSLLA + σ.v dSLLB + σ.v vLL2) + 40 ∧
      ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v dIA = idxOf n (heapList σ (σ.v dSLA) (σ.v dSLLA)) M ∧
      σ'.v dIB = idxOf n (heapList σ (σ.v dSLB) (σ.v dSLLB)) M ∧
      (let val := ∑ v ∈ toFin n (heapList σ (σ.v vLB2) (σ.v vLL2)) ∩ M, weight v +
          σ.rh (σ.v dTVA + idxOf n (heapList σ (σ.v dSLA) (σ.v dSLLA)) M) +
          σ.rh (σ.v dTVB + idxOf n (heapList σ (σ.v dSLB) (σ.v dSLLB)) M)
       if σ.v dFND = 0 ∨ σ.r 4 < val then
         σ'.r 4 = val ∧ σ'.v dBS = σ.v dSI ∧ σ'.v dBA = σ'.v dIA ∧ σ'.v dBB = σ'.v dIB ∧
           σ'.v dFND = 1
       else σ'.r 4 = σ.r 4 ∧ σ'.v dBS = σ.v dBS ∧ σ'.v dBA = σ.v dBA ∧ σ'.v dBB = σ.v dBB ∧
           σ'.v dFND = σ.v dFND) ∧
      (∀ x, ¬ CandVar x → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.ra = σ.ra ∧
      σ'.rh = σ.rh) := by
  unfold candStmt
  refine (runs_candA n edge weight σ m hR hC hlA hlB M hM).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, h1A, h1B, h1v, h1a, h1h, h1r, h1ra, h1rh⟩
  have k1 : ∀ x, ¬ CandVar x → σ1.v x = σ.v x := fun x hx =>
    h1v x (fun h => hx (Or.inl h)) (fun e => hx (by simp [e, CandVar]))
      (fun e => hx (by simp [e, CandVar])) (fun e => hx (by simp [e, CandVar]))
      (fun e => hx (by simp [e, CandVar]))
  have u1 : ∀ x, x = dFND ∨ x = dBS ∨ x = dBA ∨ x = dBB ∨ x = dSI ∨ x = vLB2 ∨ x = vLL2 ∨
      x = dTVA ∨ x = dTVB ∨ x = vZ ∨ x = vN → σ1.v x = σ.v x := by
    intro x hx
    apply h1v x <;> rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [IVar, SMVar]
  have hC1 : DPCtx n edge weight σ1 := hC.frame (u1 vN (by simp)) (u1 vZ (by simp)) h1a h1ra
  have hlX1 : heapList σ1 (σ1.v vLB2) (σ1.v vLL2) = heapList σ (σ.v vLB2) (σ.v vLL2) := by
    rw [u1 vLB2 (by simp), u1 vLL2 (by simp), heapList_of_h h1h]
  have hM1 : MarkRep n σ1 M := by intro v; rw [h1a]; exact hM v
  refine (runs_candB n edge weight σ1 m1 hR1 hC1 (by rw [hlX1]; exact hlX) M hM1).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, h2r0, h2v, h2a, h2h, h2ra, h2rh, h2r⟩
  rw [hlX1, h1rh, u1 dTVA (by simp), u1 dTVB (by simp), h1A, h1B] at h2r0
  have u2 : ∀ x, x = dFND ∨ x = dBS ∨ x = dBA ∨ x = dBB ∨ x = dSI ∨ x = vZ → σ2.v x = σ.v x := by
    intro x hx
    rw [h2v x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SWVar])]
    exact u1 x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  have h2r4 : σ2.r 4 = σ.r 4 := by rw [h2r 4 (by decide) (by decide) (by decide), h1r]
  refine (runs_candC n σ2 m2 hR2 (by rw [u2 vZ (by simp), hC.Z])
    (by rw [u2 dFND (by simp)]; exact hF)).mono ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, h3c, h3v, h3a, h3h, h3ra, h3rh⟩
  have h2IA : σ2.v dIA = σ1.v dIA := h2v dIA (by simp [SWVar])
  have h2IB : σ2.v dIB = σ1.v dIB := h2v dIB (by simp [SWVar])
  refine ⟨by rw [u1 vLL2 (by simp)] at hk2; omega, σ3, hR3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h3v dIA (by decide) (by decide) (by decide) (by decide), h2IA, h1A]
  · rw [h3v dIB (by decide) (by decide) (by decide) (by decide), h2IB, h1B]
  · simp only
    rw [h2r0, h2r4, u2 dFND (by simp), u2 dSI (by simp), u2 dBS (by simp), u2 dBA (by simp),
      u2 dBB (by simp), h2IA, h2IB] at h3c
    rw [h3v dIA (by decide) (by decide) (by decide) (by decide),
      h3v dIB (by decide) (by decide) (by decide) (by decide), h2IA, h2IB]
    exact h3c
  · intro x hx
    rw [h3v x (fun e => hx (by simp [e, CandVar])) (fun e => hx (by simp [e, CandVar]))
      (fun e => hx (by simp [e, CandVar])) (fun e => hx (by simp [e, CandVar])),
      h2v x (fun h => hx (Or.inr (Or.inl h))), k1 x hx]
  · rw [h3a, h2a, h1a]
  · rw [h3h, h2h, h1h]
  · rw [h3ra, h2ra, h1ra]
  · rw [h3rh, h2rh, h1rh]

end Solver
end WSL
end

-- ===== from Solutions/WS/DPNode2.lean =====
section
/-! # The loop over separator subsets for a fixed boundary choice -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

/-- Set the marks of the separator subset with index `mem[vT0]`. -/
def markX (n : ℕ) (vT0 : ℕ) : Stmt :=
  let L := layout n
  L.movv dSB0 vLB ;; L.movv dSL0 vLL ;; L.movv vLB vLB2 ;; L.movv vLL vLL2 ;; L.movv vTT vT0 ;;
  setMarksStmt n ;; L.movv vLB dSB0 ;; L.movv vLL dSL0

/-- Clear the marks on the separator list. -/
def clearX (n : ℕ) : Stmt :=
  let L := layout n
  L.movv dSB0 vLB ;; L.movv dSL0 vLL ;; L.movv vLB vLB2 ;; L.movv vLL vLL2 ;;
  clearMarksStmt n ;; L.movv vLB dSB0 ;; L.movv vLL dSL0

def sBody (n : ℕ) : Stmt :=
  markX n dSI ;; checkStmt n ;; .ite ((layout n).cGt vOK vZ) (candStmt n) .skip ;; clearX n

/-- Fixed data of the node while enumerating separator subsets. -/
structure SData (n : ℕ) where
  lS : List ℕ
  lX : List ℕ
  lA : List ℕ
  lB : List ℕ
  tva : ℕ
  tvb : ℕ
  rh : ℕ → ℝ

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (D : SData n)

/-- Marks while examining the subset `s` of the separator. -/
def SData.marks (I : Finset (Fin n)) (s : ℕ) : Finset (Fin n) := I ∪ decodeSet n D.lX s

def SData.ok (I : Finset (Fin n)) (s : ℕ) : Prop := GoodJ n edge D.lS D.lX (D.marks I s)

noncomputable def SData.value (I : Finset (Fin n)) (s : ℕ) : ℝ :=
  ∑ v ∈ toFin n D.lX ∩ D.marks I s, weight v + D.rh (D.tva + idxOf n D.lA (D.marks I s)) +
    D.rh (D.tvb + idxOf n D.lB (D.marks I s))

/-- The best-so-far invariant after examining subsets `< s`. -/
def BestInv (I : Finset (Fin n)) (s : ℕ) (σ : AState) : Prop :=
  σ.v dFND ≤ 1 ∧ (σ.v dFND = 0 → ∀ s' < s, ¬ D.ok edge I s') ∧
  (σ.v dFND = 1 → σ.v dBS < s ∧ D.ok edge I (σ.v dBS) ∧ σ.r 4 = D.value weight I (σ.v dBS) ∧
    σ.v dBA = idxOf n D.lA (D.marks I (σ.v dBS)) ∧ σ.v dBB = idxOf n D.lB (D.marks I (σ.v dBS)) ∧
    ∀ s' < s, D.ok edge I s' → D.value weight I s' ≤ σ.r 4)

/-- The machine state realizes the data `D`. -/
structure SRep (σ : AState) : Prop where
  lS : heapList σ (σ.v vLB) (σ.v vLL) = D.lS
  lX : heapList σ (σ.v vLB2) (σ.v vLL2) = D.lX
  lA : heapList σ (σ.v dSLA) (σ.v dSLLA) = D.lA
  lB : heapList σ (σ.v dSLB) (σ.v dSLLB) = D.lB
  tva : σ.v dTVA = D.tva
  tvb : σ.v dTVB = D.tvb
  rh : σ.rh = D.rh


def MXVar (x : ℕ) : Prop := SMVar x ∨ x = dSB0 ∨ x = dSL0 ∨ x = vTT

theorem runs_markX (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (vT0 : ℕ)
    (hT0 : vT0 = dSI ∨ vT0 = dBS)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hlX : VList n (heapList σ (σ.v vLB2) (σ.v vLL2))) (ht : σ.v vT0 < 2 ^ σ.v vLL2)
    (T : Finset (Fin n)) (hM : MarkRep n σ T) :
    Runs (markX n vT0) m (fun m' k => k ≤ 14 * σ.v vLL2 + 13 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      MarkRep n σ' (T ∪ decodeSet n (heapList σ (σ.v vLB2) (σ.v vLL2)) (σ.v vT0)) ∧
      (∀ x, ¬ MXVar x → σ'.v x = σ.v x) ∧ (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧ σ'.h = σ.h ∧
      σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  have hZ := hC.Z
  have hT0nv : vT0 < (layout n).nv := by rcases hT0 with rfl | rfl <;> exact nv_lt n _ (by decide)
  have hT0ne : vT0 ≠ dSB0 ∧ vT0 ≠ dSL0 ∧ vT0 ≠ vLB ∧ vT0 ≠ vLL := by
    rcases hT0 with rfl | rfl <;> decide
  unfold markX
  refine (runs_movv hR hZ (writable n dSB0 (by decide) (by decide)) (nv_lt n vLB (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_movv hR1 (by simp [hZ]) (writable n dSL0 (by decide) (by decide))
    (nv_lt n vLL (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_movv hR2 (by simp [hZ]) (writable n vLB (by decide) (by decide))
    (nv_lt n vLB2 (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_movv hR3 (by simp [hZ]) (writable n vLL (by decide) (by decide))
    (nv_lt n vLL2 (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_movv hR4 (by simp [hZ]) (writable n vTT (by decide) (by decide)) hT0nv).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  obtain ⟨σ5, hσ5, hR5⟩ := hR5.gen
  have h5v : ∀ x, x ≠ dSB0 → x ≠ dSL0 → x ≠ vLB → x ≠ vLL → x ≠ vTT → σ5.v x = σ.v x := by
    intro x h1 h2 h3 h4 h5; rw [hσ5]; simp [Function.update_apply, h1, h2, h3, h4, h5]
  have h5LB : σ5.v vLB = σ.v vLB2 := by rw [hσ5]; simp [Function.update_apply]
  have h5LL : σ5.v vLL = σ.v vLL2 := by rw [hσ5]; simp [Function.update_apply]
  have h5TT : σ5.v vTT = σ.v vT0 := by
    rw [hσ5]; simp [Function.update_apply, hT0ne.1, hT0ne.2.1, hT0ne.2.2.1, hT0ne.2.2.2]
  have h5SB0 : σ5.v dSB0 = σ.v vLB := by rw [hσ5]; simp [Function.update_apply]
  have h5SL0 : σ5.v dSL0 = σ.v vLL := by rw [hσ5]; simp [Function.update_apply]
  have h5a : σ5.a = σ.a := by rw [hσ5]; rfl
  have h5h : σ5.h = σ.h := by rw [hσ5]; rfl
  have h5r : σ5.r = σ.r := by rw [hσ5]; rfl
  have h5ra : σ5.ra = σ.ra := by rw [hσ5]; rfl
  have h5rh : σ5.rh = σ.rh := by rw [hσ5]; rfl
  have hC5 : DPCtx n edge weight σ5 := hC.frame (h5v vN (by decide) (by decide) (by decide)
    (by decide) (by decide)) (h5v vZ (by decide) (by decide) (by decide) (by decide) (by decide))
    h5a h5ra
  have hl5 : heapList σ5 (σ5.v vLB) (σ5.v vLL) = heapList σ (σ.v vLB2) (σ.v vLL2) := by
    rw [h5LB, h5LL, heapList_of_h h5h]
  refine (runs_setMarks n edge weight σ5 m5 hR5 hC5 (by rw [hl5]; exact hlX)
    (by rw [h5TT, h5LL]; exact ht) T (by intro v; rw [h5a]; exact hM v)).then ?_
  rintro m6 k6 ⟨hk6, σ6, hR6, h6M, hF6⟩
  rw [hl5, h5TT] at h6M
  have hZ6 : σ6.v vZ = 0 := by
    rw [hF6.v vZ (by simp [SMVar]), h5v vZ (by decide) (by decide) (by decide) (by decide)
      (by decide), hZ]
  refine (runs_movv hR6 hZ6 (writable n vLB (by decide) (by decide))
    (nv_lt n dSB0 (by decide))).then ?_
  rintro m7 _ ⟨rfl, hR7⟩
  refine (runs_movv hR7 (by simp [hZ6]) (writable n vLL (by decide) (by decide))
    (nv_lt n dSL0 (by decide))).mono ?_
  rintro m8 _ ⟨rfl, hR8⟩
  refine ⟨by rw [h5LL] at hk6; omega, _, hR8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; simp only [AState.setV_a]; exact h6M v
  · intro x hx
    simp only [AState.setV_v]
    by_cases e1 : x = vLL
    · subst e1; simp [Function.update_apply, hF6.v dSL0 (by simp [SMVar]), h5SL0]
    by_cases e2 : x = vLB
    · subst e2; simp [Function.update_apply, hF6.v dSB0 (by simp [SMVar]), h5SB0]
    rw [Function.update_of_ne e1, Function.update_of_ne e2, hF6.v x (fun h => hx (Or.inl h)),
      h5v x (fun e => hx (by simp [e, MXVar])) (fun e => hx (by simp [e, MXVar])) e2 e1
        (fun e => hx (by simp [e, MXVar]))]
  · intro A hA; simp only [AState.setV_a]; rw [hF6.a A hA, h5a]
  · simp [hF6.h, h5h]
  · simp [hF6.r, h5r]
  · simp [hF6.ra, h5ra]
  · simp [hF6.rh, h5rh]

def CXVar (x : ℕ) : Prop := SMVar x ∨ x = dSB0 ∨ x = dSL0

theorem runs_clearX (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hlX : VList n (heapList σ (σ.v vLB2) (σ.v vLL2)))
    (T : Finset (Fin n)) (hM : MarkRep n σ T) :
    Runs (clearX n) m (fun m' k => k ≤ 8 * σ.v vLL2 + 8 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      MarkRep n σ' (T \ toFin n (heapList σ (σ.v vLB2) (σ.v vLL2))) ∧
      (∀ x, ¬ CXVar x → σ'.v x = σ.v x) ∧ (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧ σ'.h = σ.h ∧
      σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  have hZ := hC.Z
  unfold clearX
  refine (runs_movv hR hZ (writable n dSB0 (by decide) (by decide)) (nv_lt n vLB (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_movv hR1 (by simp [hZ]) (writable n dSL0 (by decide) (by decide))
    (nv_lt n vLL (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_movv hR2 (by simp [hZ]) (writable n vLB (by decide) (by decide))
    (nv_lt n vLB2 (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_movv hR3 (by simp [hZ]) (writable n vLL (by decide) (by decide))
    (nv_lt n vLL2 (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
  have h4v : ∀ x, x ≠ dSB0 → x ≠ dSL0 → x ≠ vLB → x ≠ vLL → σ4.v x = σ.v x := by
    intro x h1 h2 h3 h4; rw [hσ4]; simp [Function.update_apply, h1, h2, h3, h4]
  have h4LB : σ4.v vLB = σ.v vLB2 := by rw [hσ4]; simp [Function.update_apply]
  have h4LL : σ4.v vLL = σ.v vLL2 := by rw [hσ4]; simp [Function.update_apply]
  have h4SB0 : σ4.v dSB0 = σ.v vLB := by rw [hσ4]; simp [Function.update_apply]
  have h4SL0 : σ4.v dSL0 = σ.v vLL := by rw [hσ4]; simp [Function.update_apply]
  have h4a : σ4.a = σ.a := by rw [hσ4]; rfl
  have h4h : σ4.h = σ.h := by rw [hσ4]; rfl
  have h4r : σ4.r = σ.r := by rw [hσ4]; rfl
  have h4ra : σ4.ra = σ.ra := by rw [hσ4]; rfl
  have h4rh : σ4.rh = σ.rh := by rw [hσ4]; rfl
  have hC4 : DPCtx n edge weight σ4 := hC.frame (h4v vN (by decide) (by decide) (by decide)
    (by decide)) (h4v vZ (by decide) (by decide) (by decide) (by decide)) h4a h4ra
  have hl4 : heapList σ4 (σ4.v vLB) (σ4.v vLL) = heapList σ (σ.v vLB2) (σ.v vLL2) := by
    rw [h4LB, h4LL, heapList_of_h h4h]
  refine (runs_clearMarks n edge weight σ4 m4 hR4 hC4 (by rw [hl4]; exact hlX) T
    (by intro v; rw [h4a]; exact hM v)).then ?_
  rintro m6 k6 ⟨hk6, σ6, hR6, h6M, hF6⟩
  rw [hl4] at h6M
  have hZ6 : σ6.v vZ = 0 := by
    rw [hF6.v vZ (by simp [SMVar]), h4v vZ (by decide) (by decide) (by decide) (by decide), hZ]
  refine (runs_movv hR6 hZ6 (writable n vLB (by decide) (by decide))
    (nv_lt n dSB0 (by decide))).then ?_
  rintro m7 _ ⟨rfl, hR7⟩
  refine (runs_movv hR7 (by simp [hZ6]) (writable n vLL (by decide) (by decide))
    (nv_lt n dSL0 (by decide))).mono ?_
  rintro m8 _ ⟨rfl, hR8⟩
  refine ⟨by rw [h4LL] at hk6; omega, _, hR8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; simp only [AState.setV_a]; exact h6M v
  · intro x hx
    simp only [AState.setV_v]
    by_cases e1 : x = vLL
    · subst e1; simp [Function.update_apply, hF6.v dSL0 (by simp [SMVar]), h4SL0]
    by_cases e2 : x = vLB
    · subst e2; simp [Function.update_apply, hF6.v dSB0 (by simp [SMVar]), h4SB0]
    rw [Function.update_of_ne e1, Function.update_of_ne e2, hF6.v x (fun h => hx (Or.inl h)),
      h4v x (fun e => hx (by simp [e, CXVar])) (fun e => hx (by simp [e, CXVar])) e2 e1]
  · intro A hA; simp only [AState.setV_a]; rw [hF6.a A hA, h4a]
  · simp [hF6.h, h4h]
  · simp [hF6.r, h4r]
  · simp [hF6.ra, h4ra]
  · simp [hF6.rh, h4rh]

omit edge weight in
theorem SRep.frame {σ σ' : AState} (h : SRep D σ)
    (hv : ∀ x, (x = vLB ∨ x = vLL ∨ x = vLB2 ∨ x = vLL2 ∨ x = dSLA ∨ x = dSLLA ∨ x = dSLB ∨
      x = dSLLB ∨ x = dTVA ∨ x = dTVB) → σ'.v x = σ.v x) (hh : σ'.h = σ.h) (hrh : σ'.rh = σ.rh) :
    SRep D σ' :=
  ⟨by rw [hv vLB (by simp), hv vLL (by simp), heapList_of_h hh]; exact h.lS,
   by rw [hv vLB2 (by simp), hv vLL2 (by simp), heapList_of_h hh]; exact h.lX,
   by rw [hv dSLA (by simp), hv dSLLA (by simp), heapList_of_h hh]; exact h.lA,
   by rw [hv dSLB (by simp), hv dSLLB (by simp), heapList_of_h hh]; exact h.lB,
   by rw [hv dTVA (by simp)]; exact h.tva, by rw [hv dTVB (by simp)]; exact h.tvb,
   by rw [hrh]; exact h.rh⟩

omit edge weight in
theorem marks_clear (I : Finset (Fin n)) (s : ℕ) (hI : I ⊆ toFin n D.lS)
    (hd : Disjoint (toFin n D.lS) (toFin n D.lX)) : D.marks I s \ toFin n D.lX = I := by
  ext v
  simp only [SData.marks, Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd (decodeSet_sub n D.lX s h1) h2
  · intro h; exact ⟨Or.inl h, fun h' => Finset.disjoint_left.1 hd (hI h) h'⟩

def SBVar (x : ℕ) : Prop := CandVar x ∨ KVar x ∨ MXVar x

theorem runs_sBody (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hC : DPCtx n edge weight σ) (hD : SRep D σ)
    (hVS : VList n D.lS) (hVX : VList n D.lX) (hVA : VList n D.lA) (hVB : VList n D.lB)
    (I : Finset (Fin n)) (hI : I ⊆ toFin n D.lS) (hd : Disjoint (toFin n D.lS) (toFin n D.lX))
    (hM : MarkRep n σ I) (s : ℕ) (hs : σ.v dSI = s) (hsl : s < 2 ^ D.lX.length)
    (hB : BestInv edge weight D I s σ) :
    Runs (sBody n) m (fun m' k => k ≤ D.lX.length * (16 * (D.lS.length + D.lX.length) + 20) +
        14 * (D.lA.length + D.lB.length) + 50 * D.lX.length + 80 ∧
      ∃ σ', Rel (layout n) σ' m' ∧ SRep D σ' ∧ MarkRep n σ' I ∧
        BestInv edge weight D I (s + 1) σ' ∧ σ'.v dSI = s ∧ (∀ x, ¬ SBVar x → σ'.v x = σ.v x) ∧
        (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧ σ'.h = σ.h ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  classical
  have hL := layout_wf n
  have hLX : σ.v vLL2 = D.lX.length := by rw [← heapList_length σ (σ.v vLB2) (σ.v vLL2), hD.lX]
  unfold sBody
  refine (runs_markX n edge weight dSI (Or.inl rfl) σ m hR hC (by rw [hD.lX]; exact hVX)
    (by rw [hs, hLX]; exact hsl) I hM).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, h1M, h1v, h1a, h1h, h1r, h1ra, h1rh⟩
  rw [hD.lX, hs] at h1M
  have hD1 : SRep D σ1 := SRep.frame D hD (fun x hx => h1v x (by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [MXVar, SMVar]))
    h1h h1rh
  have hC1 : DPCtx n edge weight σ1 := hC.frame' (h1v vN (by simp [MXVar, SMVar]))
    (h1v vZ (by simp [MXVar, SMVar])) h1a h1ra
  refine (runs_check n edge weight σ1 m1 hR1 hC1 (by rw [hD1.lS]; exact hVS)
    (by rw [hD1.lX]; exact hVX) _ h1M).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, h2OK, hF2⟩
  rw [hD1.lS, hD1.lX] at h2OK
  have hD2 : SRep D σ2 := SRep.frame D hD1 (fun x hx => hF2.v x (by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [KVar, CVar]))
    hF2.h hF2.rh
  have hC2 : DPCtx n edge weight σ2 := hC1.frame (hF2.v vN (by simp [KVar, CVar]))
    (hF2.v vZ (by simp [KVar, CVar])) hF2.a_eq hF2.ra
  have hM2 : MarkRep n σ2 (D.marks I s) := by intro v; rw [hF2.a_eq]; exact h1M v
  have u2 : ∀ x, x = dFND ∨ x = dBS ∨ x = dBA ∨ x = dBB ∨ x = dSI → σ2.v x = σ.v x := by
    intro x hx
    rw [hF2.v x (by rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [KVar, CVar]),
      h1v x (by rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [MXVar, SMVar])]
  have h2r : σ2.r = σ.r := by rw [hF2.r, h1r]
  have hFND : σ2.v dFND ≤ 1 := by rw [u2 dFND (by simp)]; exact hB.1
  -- the common tail: clear the separator marks
  have tail : ∀ σ3 m3, Rel (layout n) σ3 m3 → DPCtx n edge weight σ3 → SRep D σ3 →
      MarkRep n σ3 (D.marks I s) → BestInv edge weight D I (s + 1) σ3 → σ3.v dSI = s →
      (∀ x, ¬ SBVar x → σ3.v x = σ.v x) → (∀ A, A ≠ aMRK → σ3.a A = σ.a A) → σ3.h = σ.h →
      σ3.ra = σ.ra → σ3.rh = σ.rh →
      Runs (clearX n) m3 (fun m' k => k ≤ 8 * D.lX.length + 8 ∧ ∃ σ', Rel (layout n) σ' m' ∧
        SRep D σ' ∧ MarkRep n σ' I ∧ BestInv edge weight D I (s + 1) σ' ∧ σ'.v dSI = s ∧
        (∀ x, ¬ SBVar x → σ'.v x = σ.v x) ∧ (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧ σ'.h = σ.h ∧
        σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
    intro σ3 m3 hR3 hC3 hD3 hM3 hB3 hs3 hv3 ha3 hh3 hra3 hrh3
    refine (runs_clearX n edge weight σ3 m3 hR3 hC3 (by rw [hD3.lX]; exact hVX) _ hM3).mono ?_
    rintro m4 k4 ⟨hk4, σ4, hR4, h4M, h4v, h4a, h4h, h4r, h4ra, h4rh⟩
    have hL3 : σ3.v vLL2 = D.lX.length := by
      rw [← heapList_length σ3 (σ3.v vLB2) (σ3.v vLL2), hD3.lX]
    rw [hD3.lX, marks_clear D I s hI hd] at h4M
    refine ⟨by omega, σ4, hR4, SRep.frame D hD3 (fun x hx => h4v x (by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [CXVar, SMVar]))
      h4h h4rh, h4M, ?_, by rw [h4v dSI (by simp [CXVar, SMVar]), hs3], ?_,
      fun A hA => by rw [h4a A hA, ha3 A hA], by rw [h4h, hh3], by rw [h4ra, hra3],
      by rw [h4rh, hrh3]⟩
    · obtain ⟨b1, b2, b3⟩ := hB3
      have e : ∀ x, x = dFND ∨ x = dBS ∨ x = dBA ∨ x = dBB → σ4.v x = σ3.v x := by
        intro x hx; exact h4v x (by rcases hx with rfl | rfl | rfl | rfl <;> simp [CXVar, SMVar])
      refine ⟨by rw [e dFND (by simp)]; exact b1, fun h => b2 (by rw [← e dFND (by simp)]; exact h),
        fun h => ?_⟩
      obtain ⟨c1, c2, c3, c4, c5, c6⟩ := b3 (by rw [← e dFND (by simp)]; exact h)
      refine ⟨by rw [e dBS (by simp)]; exact c1, by rw [e dBS (by simp)]; exact c2,
        by rw [e dBS (by simp), h4r]; exact c3, by rw [e dBA (by simp), e dBS (by simp)]; exact c4,
        by rw [e dBB (by simp), e dBS (by simp)]; exact c5, fun s' hs' hok => by rw [h4r]; exact c6 s' hs' hok⟩
    · intro x hx
      by_cases hxc : CXVar x
      · exact absurd (Or.inr (Or.inr (by rcases hxc with h | h | h <;> simp [MXVar, h]))) hx
      · rw [h4v x hxc]; exact hv3 x hx
  apply Runs.seq
  apply Runs.ite
  · intro hc
    rw [cGt_eval hL hR2 (nv_lt n vOK (by decide)) (nv_lt n vZ (by decide)), hC2.Z, h2OK] at hc
    have hok : D.ok edge I s := by
      by_contra h
      have h' : ¬ GoodJ n edge D.lS D.lX (I ∪ decodeSet n D.lX s) := h
      rw [if_neg h'] at hc; omega
    refine (runs_cand n edge weight σ2 m2 hR2 hC2 (by rw [hD2.lX]; exact hVX)
      (by rw [hD2.lA]; exact hVA) (by rw [hD2.lB]; exact hVB) _ hM2 hFND).mono ?_
    rintro m3 k3 ⟨hk3, σ3, hR3, h3A, h3B, h3c, h3v, h3a, h3h, h3ra, h3rh⟩
    rw [hD2.lX, hD2.lA, hD2.lB, hD2.tva, hD2.tvb, hD2.rh] at h3c
    rw [hD2.lA] at h3A
    rw [hD2.lB] at h3B
    have hval : ∑ v ∈ toFin n D.lX ∩ D.marks I s, weight v + D.rh (D.tva + idxOf n D.lA (D.marks I s)) +
        D.rh (D.tvb + idxOf n D.lB (D.marks I s)) = D.value weight I s := rfl
    rw [hval, u2 dFND (by simp), u2 dSI (by simp), u2 dBS (by simp), u2 dBA (by simp),
      u2 dBB (by simp), h2r, hs] at h3c
    have hC3 : DPCtx n edge weight σ3 := hC2.frame (h3v vN (by simp [CandVar, IVar, SMVar, SWVar]))
      (h3v vZ (by simp [CandVar, IVar, SMVar, SWVar])) h3a h3ra
    have hD3 : SRep D σ3 := SRep.frame D hD2 (fun x hx => h3v x (by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [CandVar, IVar, SMVar, SWVar])) h3h h3rh
    have hB3 : BestInv edge weight D I (s + 1) σ3 := by
      obtain ⟨b1, b2, b3⟩ := hB
      by_cases hcond : σ.v dFND = 0 ∨ σ.r 4 < D.value weight I s
      · rw [if_pos hcond] at h3c
        obtain ⟨c1, c2, c3, c4, c5⟩ := h3c
        refine ⟨by rw [c5], fun h => by rw [c5] at h; omega, fun _ => ?_⟩
        refine ⟨by rw [c2]; omega, by rw [c2]; exact hok, by rw [c1, c2], by rw [c3, c2, h3A],
          by rw [c4, c2, h3B], fun s' hs' hok' => ?_⟩
        rw [c1]
        by_cases hss : s' = s
        · subst hss; exact le_rfl
        · have hs'' : s' < s := by omega
          rcases hcond with h0 | hlt
          · exact absurd hok' (b2 h0 s' hs'')
          · have hF1 : σ.v dFND = 1 := by
              by_contra h; have : σ.v dFND = 0 := by omega
              exact absurd hok' (b2 this s' hs'')
            exact le_of_lt (lt_of_le_of_lt ((b3 hF1).2.2.2.2.2 s' hs'' hok') hlt)
      · rw [if_neg hcond] at h3c
        obtain ⟨c1, c2, c3, c4, c5⟩ := h3c
        have hcond' := not_or.1 hcond
        have hF1 : σ.v dFND = 1 := by have := hcond'.1; omega
        obtain ⟨d1, d2, d3, d4, d5, d6⟩ := b3 hF1
        refine ⟨by rw [c5]; exact b1, fun h => by rw [c5] at h; omega, fun _ => ?_⟩
        refine ⟨by rw [c2]; omega, by rw [c2]; exact d2, by rw [c1, c2]; exact d3,
          by rw [c3, c2]; exact d4, by rw [c4, c2]; exact d5, fun s' hs' hok' => ?_⟩
        rw [c1]
        by_cases hss : s' = s
        · subst hss; exact not_lt.1 hcond'.2
        · exact d6 s' (by omega) hok'
    refine (tail σ3 m3 hR3 hC3 hD3 (by intro v; rw [h3a]; exact hM2 v) hB3
      (by rw [h3v dSI (by simp [CandVar, IVar, SMVar, SWVar]), u2 dSI (by simp), hs])
      (fun x hx => by
        rw [h3v x (fun h => hx (Or.inl h)), hF2.v x (fun h => hx (Or.inr (Or.inl h))),
          h1v x (fun h => hx (Or.inr (Or.inr h)))])
      (fun A hA => by rw [h3a, hF2.a_eq, h1a A hA]) (by rw [h3h, hF2.h, h1h])
      (by rw [h3ra, hF2.ra, h1ra]) (by rw [h3rh, hF2.rh, h1rh])).mono ?_
    rintro m4 k4 ⟨hk4, rest⟩
    refine ⟨?_, rest⟩
    have hLL2 : σ.v vLL2 = D.lX.length := hLX
    have e1 : σ2.v dSLLA = D.lA.length := by
      rw [← heapList_length σ2 (σ2.v dSLA) (σ2.v dSLLA), hD2.lA]
    have e2 : σ2.v dSLLB = D.lB.length := by
      rw [← heapList_length σ2 (σ2.v dSLB) (σ2.v dSLLB), hD2.lB]
    have e3 : σ2.v vLL2 = D.lX.length := by
      rw [← heapList_length σ2 (σ2.v vLB2) (σ2.v vLL2), hD2.lX]
    have e4 : σ1.v vLL = D.lS.length := by
      rw [← heapList_length σ1 (σ1.v vLB) (σ1.v vLL), hD1.lS]
    have e5 : σ1.v vLL2 = D.lX.length := by
      rw [← heapList_length σ1 (σ1.v vLB2) (σ1.v vLL2), hD1.lX]
    rw [e1, e2, e3] at hk3
    rw [e4, e5] at hk2
    rw [hLL2] at hk1
    have : D.lX.length * (16 * (D.lS.length + D.lX.length) + 20) =
      D.lX.length * (16 * (D.lS.length + D.lX.length) + 20) := rfl
    nlinarith
  · intro hc
    rw [cGt_eval hL hR2 (nv_lt n vOK (by decide)) (nv_lt n vZ (by decide)), hC2.Z, h2OK] at hc
    have hnok : ¬ D.ok edge I s := by
      intro h
      have h' : GoodJ n edge D.lS D.lX (I ∪ decodeSet n D.lX s) := h
      rw [if_pos h'] at hc; omega
    have hB2 : BestInv edge weight D I (s + 1) σ2 := by
      obtain ⟨b1, b2, b3⟩ := hB
      have eF := u2 dFND (by simp)
      refine ⟨by rw [eF]; exact b1, fun h s' hs' => ?_, fun h => ?_⟩
      all_goals rw [eF] at h
      · by_cases hss : s' = s
        · subst hss; exact hnok
        · exact b2 h s' (by omega)
      · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := b3 h
        refine ⟨by rw [u2 dBS (by simp)]; omega, by rw [u2 dBS (by simp)]; exact d2,
          by rw [u2 dBS (by simp), h2r]; exact d3, by rw [u2 dBA (by simp), u2 dBS (by simp)]; exact d4,
          by rw [u2 dBB (by simp), u2 dBS (by simp)]; exact d5, fun s' hs' hok' => ?_⟩
        rw [h2r]
        by_cases hss : s' = s
        · subst hss; exact absurd hok' hnok
        · exact d6 s' (by omega) hok'
    refine Runs.skip ?_
    refine (tail σ2 m2 hR2 hC2 hD2 hM2 hB2 (by rw [u2 dSI (by simp), hs])
      (fun x hx => by
        rw [hF2.v x (fun h => hx (Or.inr (Or.inl h))), h1v x (fun h => hx (Or.inr (Or.inr h)))])
      (fun A hA => by rw [hF2.a_eq, h1a A hA]) (by rw [hF2.h, h1h])
      (by rw [hF2.ra, h1ra]) (by rw [hF2.rh, h1rh])).mono ?_
    rintro m4 k4 ⟨hk4, rest⟩
    refine ⟨?_, rest⟩
    have e4 : σ1.v vLL = D.lS.length := by
      rw [← heapList_length σ1 (σ1.v vLB) (σ1.v vLL), hD1.lS]
    have e5 : σ1.v vLL2 = D.lX.length := by
      rw [← heapList_length σ1 (σ1.v vLB2) (σ1.v vLL2), hD1.lX]
    rw [e4, e5] at hk2
    rw [hLX] at hk1
    nlinarith

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (D : SData n)

theorem runs_sLoop (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hC : DPCtx n edge weight σ) (hD : SRep D σ)
    (hVS : VList n D.lS) (hVX : VList n D.lX) (hVA : VList n D.lA) (hVB : VList n D.lB)
    (I : Finset (Fin n)) (hI : I ⊆ toFin n D.lS) (hd : Disjoint (toFin n D.lS) (toFin n D.lX))
    (hM : MarkRep n σ I) (hPW : σ.v dPWX = 2 ^ D.lX.length) (hF : σ.v dFND = 0) :
    Runs ((layout n).forUpA dSI dPWX (sBody n)) m (fun m' k =>
      k ≤ 2 ^ D.lX.length * (D.lX.length * (16 * (D.lS.length + D.lX.length) + 20) +
        14 * (D.lA.length + D.lB.length) + 50 * D.lX.length + 83) + 2 ∧
      ∃ σ', Rel (layout n) σ' m' ∧ SRep D σ' ∧ MarkRep n σ' I ∧
        BestInv edge weight D I (2 ^ D.lX.length) σ' ∧
        (∀ x, ¬ SBVar x → x ≠ dSI → σ'.v x = σ.v x) ∧
        (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧ σ'.h = σ.h ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  set c := D.lX.length * (16 * (D.lS.length + D.lX.length) + 20) +
        14 * (D.lA.length + D.lB.length) + 50 * D.lX.length + 83
  have := runs_forUpA hL dSI dPWX (sBody n)
    (fun j σ' acc => acc ≤ 1 + c * j ∧ SRep D σ' ∧ MarkRep n σ' I ∧ BestInv edge weight D I j σ' ∧
      DPCtx n edge weight σ' ∧ (∀ x, ¬ SBVar x → x ≠ dSI → σ'.v x = σ.v x) ∧
      (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧ σ'.h = σ.h ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    (fun m' acc => acc ≤ c * 2 ^ D.lX.length + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧ SRep D σ' ∧
      MarkRep n σ' I ∧ BestInv edge weight D I (2 ^ D.lX.length) σ' ∧
      (∀ x, ¬ SBVar x → x ≠ dSI → σ'.v x = σ.v x) ∧
      (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧ σ'.h = σ.h ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    (2 ^ D.lX.length) (writable n dSI (by decide) (by decide)) (nv_lt n dPWX (by decide)) (by decide)
    (by
      intro j σ' acc c' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      refine ⟨h1, SRep.frame D h2 (fun x hx => by
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          (by simp) (by simp), fun v => by simp only [AState.setV_a]; exact h3 v, ?_,
        h5.frame (by simp) (by simp) (by simp) (by simp), fun x hx hx' => by
          simp [Function.update_of_ne hx', h6 x hx hx'], h7, h8, h9, h10⟩
      obtain ⟨b1, b2, b3⟩ := h4
      exact ⟨by simpa using b1, fun h => b2 (by simpa using h), fun h => by
        obtain ⟨d1, d2, d3, d4, d5, d6⟩ := b3 (by simpa using h)
        exact ⟨by simpa using d1, by simpa using d2, by simpa using d3, by simpa using d4,
          by simpa using d5, d6⟩⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      refine (runs_sBody edge weight D σ' m' hR' h5 h2 hVS hVX hVA hVB I hI hd h3 j hjv hj h4).mono ?_
      rintro m'' k ⟨hk, σ'', hR'', h2', h3', h4', hs'', hv'', ha'', hh'', hra'', hrh''⟩
      refine ⟨σ'', hR'', hs'', by rw [hv'' dPWX (by simp [SBVar, CandVar, IVar, SMVar, SWVar, KVar,
          CVar, MXVar]), hNv], ?_, h2', h3', h4',
        h5.frame' (hv'' vN (by simp [SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar]))
          (hv'' vZ (by simp [SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar])) ha'' hra'',
        fun x hx hx' => by rw [hv'' x hx, h6 x hx hx'], fun A hA => by rw [ha'' A hA, h7 A hA],
        by rw [hh'', h8], by rw [hra'', h9], by rw [hrh'', h10]⟩
      have : c * (j + 1) = c * j + c := by ring
      have hcdef : c = D.lX.length * (16 * (D.lS.length + D.lX.length) + 20) +
        14 * (D.lA.length + D.lB.length) + 50 * D.lX.length + 83 := rfl
      omega)
    (by
      intro σ' m' acc hR' _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      exact ⟨by have : c * 2 ^ D.lX.length = c * 2 ^ D.lX.length := rfl; omega, σ', hR', h2, h3, h4,
        h6, h7, h8, h9, h10⟩)
    σ m 0 hR hPW
    ⟨by omega, hD, hM, ⟨by rw [hF]; omega, fun _ s' hs' => absurd hs' (by omega),
      fun h => by rw [hF] at h; omega⟩, hC, fun _ _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  refine ⟨?_, h⟩
  have : c * 2 ^ D.lX.length = 2 ^ D.lX.length * c := Nat.mul_comm _ _
  omega

end Solver
end WSL
end

-- ===== from Solutions/WS/DPEntry.lean =====
section
/-! # Correctness of one DP table entry (pure mathematics) -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

theorem adjBit_zero_iff (u v : Fin n) : adjBit n edge u.val v.val = 0 ↔ ¬ (theG n edge).Adj u v := by
  rw [theG_adj]; unfold adjBit; split_ifs with h <;> simp [h]

theorem goodJ_iff_cand (lS lX : List ℕ) (I J : Finset (Fin n)) (hI : I ⊆ toFin n lS)
    (hJ : J ⊆ toFin n lX) (hd : Disjoint (toFin n lS) (toFin n lX)) :
    GoodJ n edge lS lX (I ∪ J) ↔ DP.Cand (theG n edge) I (toFin n lX) J := by
  have hXM : toFin n lX ∩ (I ∪ J) = J := by
    ext v; simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact absurd h1 (Finset.disjoint_left.1 hd (hI h2))
      · exact h2
    · intro h; exact ⟨hJ h, Or.inr h⟩
  have hSM : toFin n lS ∩ (I ∪ J) = I := by
    ext v; simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact h2
      · exact absurd (hJ h2) (Finset.disjoint_left.1 hd h1)
    · intro h; exact ⟨hI h, Or.inl h⟩
  unfold GoodJ DP.Cand
  rw [hXM, hSM]
  constructor
  · intro h
    refine ⟨hJ, ?_, ?_⟩
    · intro x hx y hy _ hxy
      exact (adjBit_zero_iff edge x y).1 ((h x hx).2 y hy) hxy
    · intro x hx y hy hxy
      exact (adjBit_zero_iff edge x y).1 ((h x hx).1 y hy) hxy
  · rintro ⟨_, hind, hnI⟩ x hx
    refine ⟨fun y hy => (adjBit_zero_iff edge x y).2 (hnI x hx y hy), fun y hy => ?_⟩
    rw [adjBit_zero_iff]
    by_cases hxy : x = y
    · subst hxy; exact (theG n edge).loopless.irrefl x
    · exact fun h => hind hx hy hxy h

/-- The set represented by a merged bitmap. -/
theorem merge_bmSet (h : ℕ → ℕ) (pA pB : ℕ) (J : Finset (Fin n))
    (hA : ∀ v < n, h (pA + v) ≤ 1) (hB : ∀ v < n, h (pB + v) ≤ 1)
    (hAB : Disjoint (Finset.univ.filter (fun v : Fin n => h (pA + v.val) = 1))
      (Finset.univ.filter (fun v : Fin n => h (pB + v.val) = 1))) :
    (Finset.univ.filter (fun v : Fin n => mergeVal n h pA pB J v.val = 1)) =
      J ∪ Finset.univ.filter (fun v : Fin n => h (pA + v.val) = 1) ∪
        Finset.univ.filter (fun v : Fin n => h (pB + v.val) = 1) ∧
    ∀ v < n, mergeVal n h pA pB J v ≤ 1 := by
  have hmem : ∀ v : Fin n, v.val ∈ J.map Fin.valEmbedding ↔ v ∈ J := by
    intro v
    simp only [Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, he⟩; rwa [Fin.ext he] at ha
    · intro h; exact ⟨v, h, rfl⟩
  constructor
  · ext v
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    unfold mergeVal
    by_cases hv : v ∈ J
    · rw [if_pos ((hmem v).2 hv)]; simp [hv]
    · rw [if_neg (fun h' => hv ((hmem v).1 h'))]
      have ha := hA v.val v.isLt
      have hb := hB v.val v.isLt
      have hd : ¬ (h (pA + v.val) = 1 ∧ h (pB + v.val) = 1) := by
        rintro ⟨h1, h2⟩
        exact Finset.disjoint_left.1 hAB (show v ∈ _ by simp [h1]) (by simp [h2])
      simp only [hv, false_or]
      omega
  · intro v hv
    unfold mergeVal
    split_ifs with h'
    · omega
    · have ha := hA v hv
      have hb := hB v hv
      by_contra hc
      have h1 : h (pA + v) = 1 := by omega
      have h2 : h (pB + v) = 1 := by omega
      exact Finset.disjoint_left.1 hAB (show (⟨v, hv⟩ : Fin n) ∈ _ by simp [h1]) (by simp [h2])

def bmSetH (n : ℕ) (h : ℕ → ℕ) (p : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v => h (p + v.val) = 1)

theorem toFin_inter_marks (lS lX : List ℕ) (I J : Finset (Fin n)) (hI : I ⊆ toFin n lS)
    (hJ : J ⊆ toFin n lX) (hd : Disjoint (toFin n lS) (toFin n lX)) :
    toFin n lX ∩ (I ∪ J) = J := by
  ext v; simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact absurd h1 (Finset.disjoint_left.1 hd (hI h2))
    · exact h2
  · intro h; exact ⟨hJ h, Or.inr h⟩

theorem dp_entry_correct (W WA WB : Finset (Fin n)) (lS lX lA lB : List ℕ)
    (hsplit : DP.SplitOK (theG n edge) W (toFin n lS) (toFin n lX) WA (toFin n lA) WB (toFin n lB))
    (hN : DP.NodeOK (theG n edge) W (toFin n lS)) (hd : Disjoint (toFin n lS) (toFin n lX))
    (vA vB : ℕ → ℝ) (pA pB : ℕ → ℕ) (h : ℕ → ℕ)
    (hTA : ∀ t < 2 ^ lA.length, DP.EntryOK (theG n edge) weight WA (decodeSet n lA t) (vA t)
      (bmSetH n h (pA t)))
    (hTB : ∀ t < 2 ^ lB.length, DP.EntryOK (theG n edge) weight WB (decodeSet n lB t) (vB t)
      (bmSetH n h (pB t)))
    (I : Finset (Fin n)) (hI : I ⊆ toFin n lS) (bs : ℕ)
    (hok : GoodJ n edge lS lX (I ∪ decodeSet n lX bs))
    (hbest : ∀ s' < 2 ^ lX.length, GoodJ n edge lS lX (I ∪ decodeSet n lX s') →
      ∑ v ∈ toFin n lX ∩ (I ∪ decodeSet n lX s'), weight v +
          vA (idxOf n lA (I ∪ decodeSet n lX s')) + vB (idxOf n lB (I ∪ decodeSet n lX s')) ≤
        ∑ v ∈ toFin n lX ∩ (I ∪ decodeSet n lX bs), weight v +
          vA (idxOf n lA (I ∪ decodeSet n lX bs)) + vB (idxOf n lB (I ∪ decodeSet n lX bs))) :
    DP.EntryOK (theG n edge) weight W I
      (∑ v ∈ toFin n lX ∩ (I ∪ decodeSet n lX bs), weight v +
          vA (idxOf n lA (I ∪ decodeSet n lX bs)) + vB (idxOf n lB (I ∪ decodeSet n lX bs)))
      (decodeSet n lX bs ∪ bmSetH n h (pA (idxOf n lA (I ∪ decodeSet n lX bs))) ∪
        bmSetH n h (pB (idxOf n lB (I ∪ decodeSet n lX bs)))) := by
  set JX := decodeSet n lX bs
  have hJX : JX ⊆ toFin n lX := decodeSet_sub n lX bs
  have hA : ∀ T, T ⊆ toFin n lA → DP.EntryOK (theG n edge) weight WA T (vA (idxOf n lA T))
      (bmSetH n h (pA (idxOf n lA T))) := by
    intro T hT
    have := hTA (idxOf n lA T) (idxOf_lt n lA T)
    rwa [decodeSet_idxOf, Finset.inter_eq_left.2 hT] at this
  have hB : ∀ T, T ⊆ toFin n lB → DP.EntryOK (theG n edge) weight WB T (vB (idxOf n lB T))
      (bmSetH n h (pB (idxOf n lB T))) := by
    intro T hT
    have := hTB (idxOf n lB T) (idxOf_lt n lB T)
    rwa [decodeSet_idxOf, Finset.inter_eq_left.2 hT] at this
  have hc : DP.Cand (theG n edge) I (toFin n lX) JX :=
    (goodJ_iff_cand edge lS lX I JX hI hJX hd).1 hok
  have key := DP.combine_entry weight hsplit hN hI (fun T => vA (idxOf n lA T))
    (fun T => vB (idxOf n lB T)) (fun T => bmSetH n h (pA (idxOf n lA T)))
    (fun T => bmSetH n h (pB (idxOf n lB T))) hA hB JX hc (by
      intro JX' hc'
      have hJX' : JX' ⊆ toFin n lX := hc'.1
      obtain ⟨s', hs', hdec⟩ := exists_decode n lX JX' hJX'
      have := hbest s' hs' (by rw [hdec]; exact (goodJ_iff_cand edge lS lX I JX' hI hJX' hd).2 hc')
      rw [hdec, toFin_inter_marks lS lX I JX' hI hJX' hd, toFin_inter_marks lS lX I JX hI hJX hd]
        at this
      simp only [idxOf_inter]
      exact this)
  simp only [idxOf_inter] at key
  rw [toFin_inter_marks lS lX I JX hI hJX hd]
  exact key

end Solver
end WSL
end

-- ===== from Solutions/WS/DPNode3.lean =====
section
/-! # One boundary choice: find the best separator subset, store value and bitmap -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def tA (n : ℕ) : Stmt :=
  let L := layout n
  L.movv vTT dTI ;; setMarksStmt n ;; L.setv dFND 0 ;; L.forUpA dSI dPWX (sBody n)

def tB (n : ℕ) : Stmt :=
  let L := layout n
  L.addv vXd dTVJ dTI ;; L.rseth vXd 4 ;; markX n dBS ;;
  L.addv vXd dTSA dBA ;; L.geth vPA vXd ;; L.addv vXd dTSB dBB ;; L.geth vPB vXd

def tC (n : ℕ) : Stmt :=
  let L := layout n
  bmStmt n ;; clearX n ;; L.addv vXd dTSJ dTI ;; L.seth vXd vPN ;; clearMarksStmt n

def tBody (n : ℕ) : Stmt := tA n ;; tB n ;; tC n

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (D : SData n)

def TAVar (x : ℕ) : Prop := SBVar x ∨ x = dSI ∨ x = vTT

theorem runs_tA (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hC : DPCtx n edge weight σ) (hD : SRep D σ)
    (hVS : VList n D.lS) (hVX : VList n D.lX) (hVA : VList n D.lA) (hVB : VList n D.lB)
    (hd : Disjoint (toFin n D.lS) (toFin n D.lX))
    (hM : MarkRep n σ ∅) (hPW : σ.v dPWX = 2 ^ D.lX.length) (ht : σ.v dTI < 2 ^ D.lS.length) :
    Runs (tA n) m (fun m' k =>
      k ≤ 2 ^ D.lX.length * (D.lX.length * (16 * (D.lS.length + D.lX.length) + 20) +
        14 * (D.lA.length + D.lB.length) + 50 * D.lX.length + 83) + 14 * D.lS.length + 12 ∧
      ∃ σ', Rel (layout n) σ' m' ∧ SRep D σ' ∧
        MarkRep n σ' (decodeSet n D.lS (σ.v dTI)) ∧
        BestInv edge weight D (decodeSet n D.lS (σ.v dTI)) (2 ^ D.lX.length) σ' ∧
        (∀ x, ¬ TAVar x → σ'.v x = σ.v x) ∧
        (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧ σ'.h = σ.h ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  have hZ := hC.Z
  have hLS : σ.v vLL = D.lS.length := by rw [← heapList_length σ (σ.v vLB) (σ.v vLL), hD.lS]
  unfold tA
  refine (runs_movv hR hZ (writable n vTT (by decide) (by decide)) (nv_lt n dTI (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have h1v : ∀ x, x ≠ vTT → σ1.v x = σ.v x := fun x hx => by rw [hσ1]; simp [Function.update_of_ne hx]
  have h1T : σ1.v vTT = σ.v dTI := by rw [hσ1]; simp
  have hC1 : DPCtx n edge weight σ1 := hC.frame (h1v vN (by decide)) (h1v vZ (by decide))
    (by rw [hσ1]; rfl) (by rw [hσ1]; rfl)
  have hD1 : SRep D σ1 := SRep.frame D hD (fun x hx => h1v x (by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    (by rw [hσ1]; rfl) (by rw [hσ1]; rfl)
  refine (runs_setMarks n edge weight σ1 m1 hR1 hC1 (by rw [hD1.lS]; exact hVS)
    (by rw [h1T, h1v vLL (by decide), hLS]; exact ht) ∅
    (by intro v; rw [show σ1.a = σ.a by rw [hσ1]; rfl]; exact hM v)).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, h2M, hF2⟩
  rw [hD1.lS, h1T, Finset.empty_union] at h2M
  have hZ2 : σ2.v vZ = 0 := by rw [hF2.v vZ (by simp [SMVar]), h1v vZ (by decide), hZ]
  refine (runs_setv hL hR2 (writable n dFND (by decide) (by decide)) 0).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
  have h3v : ∀ x, ¬ SMVar x → x ≠ vTT → x ≠ dFND → σ3.v x = σ.v x := by
    intro x h1 h2 h3; rw [hσ3]; simp [Function.update_of_ne h3, hF2.v x h1, h1v x h2]
  have hC3 : DPCtx n edge weight σ3 := hC.frame' (h3v vN (by simp [SMVar]) (by decide) (by decide))
    (h3v vZ (by simp [SMVar]) (by decide) (by decide))
    (fun A hA => by rw [hσ3]; simp only [AState.setV_a]; rw [hF2.a A hA, hσ1]; rfl)
    (by rw [hσ3]; simp only [AState.setV_ra]; rw [hF2.ra, hσ1]; rfl)
  have hD3 : SRep D σ3 := by
    refine SRep.frame D hD (fun x hx => h3v x (by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [SMVar])
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) ?_ ?_
    · rw [hσ3]; simp only [AState.setV_h]; rw [hF2.h, hσ1]; rfl
    · rw [hσ3]; simp only [AState.setV_rh]; rw [hF2.rh, hσ1]; rfl
  have hI : decodeSet n D.lS (σ.v dTI) ⊆ toFin n D.lS := decodeSet_sub n D.lS _
  refine (runs_sLoop edge weight D σ3 m3 hR3 hC3 hD3 hVS hVX hVA hVB _ hI hd
    (by intro v; rw [hσ3]; exact h2M v)
    (by rw [h3v dPWX (by simp [SMVar]) (by decide) (by decide), hPW])
    (by rw [hσ3]; simp)).mono ?_
  rintro m4 k4 ⟨hk4, σ4, hR4, hD4, hM4, hB4, h4v, h4a, h4h, h4ra, h4rh⟩
  refine ⟨by rw [h1v vLL (by decide), hLS] at hk2; omega, σ4, hR4, hD4, hM4, hB4, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [h4v x (fun h => hx (Or.inl h)) (fun e => hx (Or.inr (Or.inl e))),
      h3v x (fun h => hx (Or.inl (Or.inr (Or.inr (Or.inl h)))))
        (fun e => hx (Or.inr (Or.inr e))) (fun e => hx (by simp [e, TAVar, SBVar, CandVar]))]
  · intro A hA
    rw [h4a A hA, hσ3]; simp only [AState.setV_a]; rw [hF2.a A hA, hσ1]; rfl
  · rw [h4h, hσ3]; simp only [AState.setV_h]; rw [hF2.h, hσ1]; rfl
  · rw [h4ra, hσ3]; simp only [AState.setV_ra]; rw [hF2.ra, hσ1]; rfl
  · rw [h4rh, hσ3]; simp only [AState.setV_rh]; rw [hF2.rh, hσ1]; rfl

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (D : SData n)

omit weight in
theorem ok_zero (I : Finset (Fin n)) (hI : I ⊆ toFin n D.lS)
    (hd : Disjoint (toFin n D.lS) (toFin n D.lX)) : D.ok edge I 0 := by
  have h0 : decodeSet n D.lX 0 = ∅ := by
    ext v; simp [decodeSet]
  unfold SData.ok SData.marks GoodJ
  intro x hx
  rw [h0, Finset.union_empty] at hx
  exact absurd (Finset.mem_inter.1 hx).1 (Finset.disjoint_left.1 hd (hI (Finset.mem_inter.1 hx).2))

theorem BestInv.found (I : Finset (Fin n)) (hI : I ⊆ toFin n D.lS)
    (hd : Disjoint (toFin n D.lS) (toFin n D.lX)) (σ : AState)
    (hB : BestInv edge weight D I (2 ^ D.lX.length) σ) : σ.v dFND = 1 := by
  obtain ⟨b1, b2, _⟩ := hB
  by_contra h
  exact b2 (by omega) 0 (by positivity) (ok_zero edge D I hI hd)

def TBVar (x : ℕ) : Prop := MXVar x ∨ x = vXd ∨ x = vPA ∨ x = vPB

theorem runs_tB (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hC : DPCtx n edge weight σ) (hD : SRep D σ) (hVX : VList n D.lX)
    (I : Finset (Fin n)) (hM : MarkRep n σ I) (hBS : σ.v dBS < 2 ^ D.lX.length) :
    Runs (tB n) m (fun m' k => k ≤ 14 * D.lX.length + 25 ∧
      ∃ σ', Rel (layout n) σ' m' ∧
        SRep ({ D with rh := Function.update D.rh (σ.v dTVJ + σ.v dTI) (σ.r 4) } : SData n) σ' ∧
        MarkRep n σ' (I ∪ decodeSet n D.lX (σ.v dBS)) ∧
        σ'.rh = Function.update σ.rh (σ.v dTVJ + σ.v dTI) (σ.r 4) ∧
        σ'.v vPA = σ.h (σ.v dTSA + σ.v dBA) ∧ σ'.v vPB = σ.h (σ.v dTSB + σ.v dBB) ∧
        (∀ x, ¬ TBVar x → σ'.v x = σ.v x) ∧ (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧ σ'.h = σ.h ∧
        σ'.r = σ.r ∧ σ'.ra = σ.ra) := by
  have hL := layout_wf n
  have hZ := hC.Z
  have hLX : σ.v vLL2 = D.lX.length := by rw [← heapList_length σ (σ.v vLB2) (σ.v vLL2), hD.lX]
  unfold tB
  refine (runs_addv hL hR (writable n vXd (by decide) (by decide)) (nv_lt n dTVJ (by decide))
    (nv_lt n dTI (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_rseth hL hR1 (nv_lt n vXd (by decide)) (nr_lt n 4 (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have h2v : ∀ x, x ≠ vXd → σ2.v x = σ.v x := fun x hx => by rw [hσ2]; simp [Function.update_of_ne hx]
  have h2a : σ2.a = σ.a := by rw [hσ2]; rfl
  have h2h : σ2.h = σ.h := by rw [hσ2]; rfl
  have h2r : σ2.r = σ.r := by rw [hσ2]; rfl
  have h2ra : σ2.ra = σ.ra := by rw [hσ2]; rfl
  have h2rh : σ2.rh = Function.update σ.rh (σ.v dTVJ + σ.v dTI) (σ.r 4) := by
    rw [hσ2]; simp
  have hC2 : DPCtx n edge weight σ2 := hC.frame (h2v vN (by decide)) (h2v vZ (by decide)) h2a h2ra
  refine (runs_markX n edge weight dBS (Or.inr rfl) σ2 m2 hR2 hC2
    (by rw [h2v vLB2 (by decide), h2v vLL2 (by decide), heapList_of_h h2h, hD.lX]; exact hVX)
    (by rw [h2v dBS (by decide), h2v vLL2 (by decide), hLX]; exact hBS) I
    (by intro v; rw [h2a]; exact hM v)).then ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, h3M, h3v, h3a, h3h, h3r, h3ra, h3rh⟩
  rw [h2v vLB2 (by decide), h2v vLL2 (by decide), heapList_of_h h2h, hD.lX, h2v dBS (by decide)] at h3M
  refine (runs_addv hL hR3 (writable n vXd (by decide) (by decide)) (nv_lt n dTSA (by decide))
    (nv_lt n dBA (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_geth hL hR4 (writable n vPA (by decide) (by decide)) (nv_lt n vXd (by decide))).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine (runs_addv hL hR5 (writable n vXd (by decide) (by decide)) (nv_lt n dTSB (by decide))
    (nv_lt n dBB (by decide))).then ?_
  rintro m6 _ ⟨rfl, hR6⟩
  refine (runs_geth hL hR6 (writable n vPB (by decide) (by decide)) (nv_lt n vXd (by decide))).mono ?_
  rintro m7 _ ⟨rfl, hR7⟩
  obtain ⟨σ7, hσ7, hR7⟩ := hR7.gen
  have k3 : ∀ x, ¬ MXVar x → x ≠ vXd → σ3.v x = σ.v x := fun x h1 h2 => by rw [h3v x h1, h2v x h2]
  have h7v : ∀ x, x ≠ vXd → x ≠ vPA → x ≠ vPB → σ7.v x = σ3.v x := by
    intro x h1 h2 h3; rw [hσ7]; simp [Function.update_apply, h1, h2, h3]
  have h7h : σ7.h = σ.h := by rw [hσ7]; simp only [AState.setV_h]; rw [h3h, h2h]
  rw [h2v vLL2 (by decide), hLX] at hk3
  refine ⟨by omega, σ7, hR7, ?_, by intro v; rw [hσ7]; exact h3M v, by rw [hσ7]; simp [h3rh, h2rh],
    ?_, ?_, ?_, ?_, h7h, by rw [hσ7]; simp [h3r, h2r], by rw [hσ7]; simp [h3ra, h2ra]⟩
  · have hD' : SRep ({ D with rh := Function.update D.rh (σ.v dTVJ + σ.v dTI) (σ.r 4) } : SData n) σ2 :=
      ⟨by rw [h2v vLB (by decide), h2v vLL (by decide), heapList_of_h h2h]; exact hD.lS,
       by rw [h2v vLB2 (by decide), h2v vLL2 (by decide), heapList_of_h h2h]; exact hD.lX,
       by rw [h2v dSLA (by decide), h2v dSLLA (by decide), heapList_of_h h2h]; exact hD.lA,
       by rw [h2v dSLB (by decide), h2v dSLLB (by decide), heapList_of_h h2h]; exact hD.lB,
       by rw [h2v dTVA (by decide)]; exact hD.tva, by rw [h2v dTVB (by decide)]; exact hD.tvb,
       by rw [h2rh, hD.rh]⟩
    refine SRep.frame _ hD' (fun x hx => ?_) (by rw [h7h, h2h]) (by rw [hσ7]; simp [h3rh])
    · rw [h7v x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        h3v x (by rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [MXVar, SMVar])]
  · rw [hσ7]; simp [Function.update_apply, h3h, h2h]
    rw [k3 dTSA (by simp [MXVar, SMVar]) (by decide), k3 dBA (by simp [MXVar, SMVar]) (by decide)]
  · rw [hσ7]; simp [Function.update_apply, h3h, h2h]
    rw [k3 dTSB (by simp [MXVar, SMVar]) (by decide), k3 dBB (by simp [MXVar, SMVar]) (by decide)]
  · intro x hx
    rw [h7v x (fun e => hx (by simp [e, TBVar])) (fun e => hx (by simp [e, TBVar]))
      (fun e => hx (by simp [e, TBVar])), k3 x (fun h => hx (Or.inl h)) (fun e => hx (by simp [e, TBVar]))]
  · intro A hA; rw [hσ7]; simp only [AState.setV_a]; rw [h3a A hA, h2a]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (D : SData n)

def TCVar (x : ℕ) : Prop := BVar x ∨ CXVar x ∨ SMVar x ∨ x = vXd

/-- All cells of a heap list lie below `b`. -/
def ListBelow (σ : AState) (bv lv : ℕ) (b : ℕ) : Prop := σ.v bv + σ.v lv ≤ b

theorem runs_tC (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hC : DPCtx n edge weight σ) (hD : SRep D σ) (hVS : VList n D.lS) (hVX : VList n D.lX)
    (I J : Finset (Fin n)) (hI : I ⊆ toFin n D.lS) (hJ : J ⊆ toFin n D.lX)
    (hd : Disjoint (toFin n D.lS) (toFin n D.lX)) (hM : MarkRep n σ (I ∪ J))
    (hA : σ.v vPA + n ≤ σ.v vHP) (hB : σ.v vPB + n ≤ σ.v vHP)
    (H0 : ℕ) (hSb : ListBelow σ vLB vLL H0) (hXb : ListBelow σ vLB2 vLL2 H0)
    (hH0 : H0 ≤ σ.v dTSJ + σ.v dTI) (hTS : σ.v dTSJ + σ.v dTI < σ.v vHP) :
    Runs (tC n) m (fun m' k => k ≤ 15 * n + 40 * (D.lS.length + D.lX.length) + 30 ∧
      ∃ σ', Rel (layout n) σ' m' ∧ MarkRep n σ' ∅ ∧
        σ'.v vHP = σ.v vHP + n ∧
        (∀ v < n, σ'.h (σ.v vHP + v) = mergeVal n σ.h (σ.v vPA) (σ.v vPB) J v) ∧
        σ'.h (σ.v dTSJ + σ.v dTI) = σ.v vHP ∧
        (∀ j < σ.v vHP, j ≠ σ.v dTSJ + σ.v dTI → σ'.h j = σ.h j) ∧
        (∀ x, ¬ TCVar x → σ'.v x = σ.v x) ∧ (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧
        σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  have hZ := hC.Z
  have hLX : σ.v vLL2 = D.lX.length := by rw [← heapList_length σ (σ.v vLB2) (σ.v vLL2), hD.lX]
  have hLS : σ.v vLL = D.lS.length := by rw [← heapList_length σ (σ.v vLB) (σ.v vLL), hD.lS]
  unfold tC
  refine (runs_bm n edge weight σ m hR hC hA hB (by rw [hD.lX]; exact hVX)
    (by unfold ListBelow at hXb; omega) (I ∪ J) hM).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, h1PN, h1HP, h1h, h1m, h1v, h1a, h1r, h1ra, h1rh⟩
  rw [hD.lX, toFin_inter_marks D.lS D.lX I J hI hJ hd] at h1m
  have hC1 : DPCtx n edge weight σ1 := hC.frame (h1v vN (by simp [BVar])) (h1v vZ (by simp [BVar]))
    h1a h1ra
  have hX1 : heapList σ1 (σ1.v vLB2) (σ1.v vLL2) = D.lX := by
    rw [h1v vLB2 (by simp [BVar]), h1v vLL2 (by simp [BVar])]
    unfold heapList
    rw [← hD.lX]
    apply List.map_congr_left
    intro k hk
    exact h1h _ (by unfold ListBelow at hXb; simp at hk; omega)
  refine (runs_clearX n edge weight σ1 m1 hR1 hC1 (by rw [hX1]; exact hVX) (I ∪ J)
    (by intro v; rw [h1a]; exact hM v)).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, h2M, h2v, h2a, h2h, h2r, h2ra, h2rh⟩
  have hIJ : (I ∪ J) \ toFin n D.lX = I := by
    ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd (hJ h1) h2
    · intro h; exact ⟨Or.inl h, fun h' => Finset.disjoint_left.1 hd (hI h) h'⟩
  rw [hX1, hIJ] at h2M
  have e2 : ∀ x, ¬ CXVar x → ¬ BVar x → σ2.v x = σ.v x := fun x h1 h2 => by rw [h2v x h1, h1v x h2]
  refine (runs_addv hL hR2 (writable n vXd (by decide) (by decide)) (nv_lt n dTSJ (by decide))
    (nv_lt n dTI (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_seth hL hR3 (nv_lt n vXd (by decide)) (nv_lt n vPN (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
  have h4a : σ4.a = σ2.a := by rw [hσ4]; rfl
  have h4idx : σ2.v dTSJ + σ2.v dTI = σ.v dTSJ + σ.v dTI := by
    rw [e2 dTSJ (by simp [CXVar, SMVar]) (by simp [BVar]), e2 dTI (by simp [CXVar, SMVar]) (by simp [BVar])]
  have h4PN : σ2.v vPN = σ.v vHP := by rw [h2v vPN (by simp [CXVar, SMVar]), h1PN]
  have h4h : σ4.h = Function.update σ2.h (σ.v dTSJ + σ.v dTI) (σ.v vHP) := by
    rw [hσ4]; simp [h4idx, h4PN]
  have h4v : ∀ x, x ≠ vXd → σ4.v x = σ2.v x := fun x hx => by rw [hσ4]; simp [Function.update_of_ne hx]
  have hC4 : DPCtx n edge weight σ4 := hC1.frame' (by rw [h4v vN (by decide), h2v vN (by simp [CXVar, SMVar])])
    (by rw [h4v vZ (by decide), h2v vZ (by simp [CXVar, SMVar])])
    (fun A hA => by rw [h4a, h2a A hA]) (by rw [hσ4]; simp [h2ra])
  have hS4 : heapList σ4 (σ4.v vLB) (σ4.v vLL) = D.lS := by
    rw [h4v vLB (by decide), h4v vLL (by decide), e2 vLB (by simp [CXVar, SMVar]) (by simp [BVar]),
      e2 vLL (by simp [CXVar, SMVar]) (by simp [BVar])]
    unfold heapList
    rw [← hD.lS]
    apply List.map_congr_left
    intro k hk
    simp at hk
    unfold ListBelow at hSb
    rw [h4h, Function.update_of_ne (by omega), h2h, h1h _ (by omega)]
  refine (runs_clearMarks n edge weight σ4 m4 hR4 hC4 (by rw [hS4]; exact hVS) I
    (by intro v; rw [h4a]; exact h2M v)).mono ?_
  rintro m5 k5 ⟨hk5, σ5, hR5, h5M, hF5⟩
  rw [hS4, Finset.sdiff_eq_empty_iff_subset.2 hI] at h5M
  rw [hLX] at hk1
  rw [h1v vLL2 (by simp [BVar]), hLX] at hk2
  rw [show σ4.v vLL = D.lS.length by rw [← heapList_length σ4 (σ4.v vLB) (σ4.v vLL), hS4]] at hk5
  refine ⟨by omega, σ5, hR5, h5M, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hF5.v vHP (by simp [SMVar]), h4v vHP (by decide), h2v vHP (by simp [CXVar, SMVar]), h1HP]
  · intro v hv
    rw [hF5.h, h4h, Function.update_of_ne (by omega), h2h, h1m v hv]
  · rw [hF5.h, h4h]; simp
  · intro j hj hne
    rw [hF5.h, h4h, Function.update_of_ne hne, h2h, h1h j hj]
  · intro x hx
    rw [hF5.v x (fun h => hx (Or.inr (Or.inr (Or.inl h)))), h4v x (fun e => hx (by simp [e, TCVar])),
      e2 x (fun h => hx (Or.inr (Or.inl h))) (fun h => hx (Or.inl h))]
  · intro A hA
    rw [hF5.a A hA, h4a, h2a A hA, h1a]
  · rw [hF5.r, hσ4]; simp [h2r, h1r]
  · rw [hF5.ra, hσ4]; simp [h2ra, h1ra]
  · rw [hF5.rh, hσ4]; simp [h2rh, h1rh]

end Solver
end WSL
end

-- ===== from Solutions/WS/DPNode4.lean =====
section
/-! # A correct table entry from one run of `tBody` -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

/-- A correct table of a node: for every boundary index an optimal entry and a 0/1 bitmap below
`H0`; table cells below `H0` / `R0`. -/
def TabOK (h : ℕ → ℕ) (rh : ℕ → ℝ) (W : Finset (Fin n)) (l : List ℕ) (tv ts H0 R0 : ℕ) : Prop :=
  ∀ t < 2 ^ l.length,
    DP.EntryOK (theG n edge) weight W (decodeSet n l t) (rh (tv + t)) (bmSetH n h (h (ts + t))) ∧
    (∀ v < n, h (h (ts + t) + v) ≤ 1) ∧ h (ts + t) + n ≤ H0 ∧ ts + t < H0 ∧ tv + t < R0

theorem TabOK.mono {h h' : ℕ → ℕ} {rh rh' : ℕ → ℝ} {W : Finset (Fin n)} {l : List ℕ}
    {tv ts H0 R0 : ℕ} (hT : TabOK edge weight h rh W l tv ts H0 R0)
    (hh : ∀ j < H0, h' j = h j) (hrh : ∀ j < R0, rh' j = rh j) :
    TabOK edge weight h' rh' W l tv ts H0 R0 := by
  intro t ht
  obtain ⟨h1, h2, h3, h4, h5⟩ := hT t ht
  have e1 : h' (ts + t) = h (ts + t) := hh _ h4
  have e2 : bmSetH n h' (h' (ts + t)) = bmSetH n h (h (ts + t)) := by
    rw [e1]; ext v; simp only [bmSetH, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hh _ (by have := v.isLt; omega)]
  refine ⟨by rw [hrh _ h5, e2]; exact h1, fun v hv => by rw [e1, hh _ (by omega)]; exact h2 v hv,
    by rw [e1]; exact h3, h4, h5⟩

/-- Static data of an internal node during its table computation. -/
structure NData (n : ℕ) extends SData n where
  tsa : ℕ
  tsb : ℕ
  tvj : ℕ
  tsj : ℕ
  W : Finset (Fin n)
  WA : Finset (Fin n)
  WB : Finset (Fin n)
  H0 : ℕ
  R0 : ℕ

/-- The static facts about a node. -/
structure NFacts (N : NData n) : Prop where
  vS : VList n N.lS
  vX : VList n N.lX
  vA : VList n N.lA
  vB : VList n N.lB
  disj : Disjoint (toFin n N.lS) (toFin n N.lX)
  split : DP.SplitOK (theG n edge) N.W (toFin n N.lS) (toFin n N.lX) N.WA (toFin n N.lA) N.WB
    (toFin n N.lB)
  node : DP.NodeOK (theG n edge) N.W (toFin n N.lS)
  hj : N.H0 ≤ N.tsj
  rj : N.R0 ≤ N.tvj

/-- The machine state realizes the node data (besides `SRep`). -/
structure NRep (N : NData n) (σ : AState) : Prop where
  s : SRep N.toSData σ
  tsa : σ.v dTSA = N.tsa
  tsb : σ.v dTSB = N.tsb
  tvj : σ.v dTVJ = N.tvj
  tsj : σ.v dTSJ = N.tsj
  pwx : σ.v dPWX = 2 ^ N.lX.length
  sb : ListBelow σ vLB vLL N.H0
  xb : ListBelow σ vLB2 vLL2 N.H0
  ab : ListBelow σ dSLA dSLLA N.H0
  bb : ListBelow σ dSLB dSLLB N.H0
  tabA : TabOK edge weight σ.h σ.rh N.WA N.lA N.tva N.tsa N.H0 N.R0
  tabB : TabOK edge weight σ.h σ.rh N.WB N.lB N.tvb N.tsb N.H0 N.R0

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

def TBodyVar (x : ℕ) : Prop := TAVar x ∨ TBVar x ∨ TCVar x

set_option maxHeartbeats 1000000 in
theorem runs_tBody (N : NData n) (hF : NFacts edge N) (σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ) (hN : NRep edge weight N σ)
    (hM : MarkRep n σ ∅) (t : ℕ) (ht : σ.v dTI = t) (htl : t < 2 ^ N.lS.length)
    (hHP : N.tsj + 2 ^ N.lS.length ≤ σ.v vHP) (hH0 : N.H0 ≤ σ.v vHP) :
    Runs (tBody n) m (fun m' k =>
      k ≤ 2 ^ N.lX.length * (N.lX.length * (16 * (N.lS.length + N.lX.length) + 20) +
        14 * (N.lA.length + N.lB.length) + 50 * N.lX.length + 83) + 15 * n +
        60 * (N.lS.length + N.lX.length) + 70 ∧
      ∃ σ', Rel (layout n) σ' m' ∧
        DP.EntryOK (theG n edge) weight N.W (decodeSet n N.lS t) (σ'.rh (N.tvj + t))
          (bmSetH n σ'.h (σ'.h (N.tsj + t))) ∧
        (∀ v < n, σ'.h (σ'.h (N.tsj + t) + v) ≤ 1) ∧ σ'.h (N.tsj + t) = σ.v vHP ∧
        σ'.v vHP = σ.v vHP + n ∧ (∀ j < σ.v vHP, j ≠ N.tsj + t → σ'.h j = σ.h j) ∧
        (∀ j, j ≠ N.tvj + t → σ'.rh j = σ.rh j) ∧ MarkRep n σ' ∅ ∧
        (∀ x, ¬ TBodyVar x → σ'.v x = σ.v x) ∧ (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧
        σ'.ra = σ.ra) := by
  classical
  set D := N.toSData
  have hD := hN.s
  unfold tBody
  refine (runs_tA edge weight D σ m hR hC hD hF.vS hF.vX hF.vA hF.vB hF.disj hM hN.pwx
    (by rw [ht]; exact htl)).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, hD1, hM1, hB1, h1v, h1a, h1h, h1ra, h1rh⟩
  rw [ht] at hM1 hB1
  set I := decodeSet n N.lS t
  have hI : I ⊆ toFin n N.lS := decodeSet_sub n N.lS t
  have hF1 : σ1.v dFND = 1 := BestInv.found edge weight D I hI hF.disj σ1 hB1
  obtain ⟨-, -, hb⟩ := hB1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb hF1
  set bs := σ1.v dBS
  have hC1 : DPCtx n edge weight σ1 := hC.frame' (h1v vN (by simp [TAVar, SBVar, CandVar, IVar,
    SMVar, SWVar, KVar, CVar, MXVar])) (h1v vZ (by simp [TAVar, SBVar, CandVar, IVar, SMVar, SWVar,
    KVar, CVar, MXVar])) h1a h1ra
  refine (runs_tB edge weight D σ1 m1 hR1 hC1 hD1 hF.vX I hM1 b1).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hD2, hM2, h2rh, h2PA, h2PB, h2v, h2a, h2h, h2r, h2ra⟩
  set M := D.marks I bs
  set J := decodeSet n N.lX bs
  have hJ : J ⊆ toFin n N.lX := decodeSet_sub n N.lX bs
  -- variables untouched by tA and tB
  have u12 : ∀ x, ¬ TAVar x → ¬ TBVar x → σ2.v x = σ.v x := fun x h1 h2 => by
    rw [h2v x h2, h1v x h1]
  have hσ2h : σ2.h = σ.h := by rw [h2h, h1h]
  have eTSA : σ1.v dTSA = N.tsa := by
    rw [h1v dTSA (by simp [TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar]), hN.tsa]
  have eTSB : σ1.v dTSB = N.tsb := by
    rw [h1v dTSB (by simp [TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar]), hN.tsb]
  have hiA : σ1.v dBA < 2 ^ N.lA.length := by rw [b4]; exact idxOf_lt n _ _
  have hiB : σ1.v dBB < 2 ^ N.lB.length := by rw [b5]; exact idxOf_lt n _ _
  obtain ⟨tA1, tA2, tA3, tA4, tA5⟩ := hN.tabA _ hiA
  obtain ⟨tB1, tB2, tB3, tB4, tB5⟩ := hN.tabB _ hiB
  have hHP2 : σ2.v vHP = σ.v vHP := u12 vHP (by simp [TAVar, SBVar, CandVar, IVar, SMVar, SWVar,
    KVar, CVar, MXVar]) (by simp [TBVar, MXVar, SMVar])
  have hPA2 : σ2.v vPA = σ.h (N.tsa + σ1.v dBA) := by rw [h2PA, eTSA, h1h]
  have hPB2 : σ2.v vPB = σ.h (N.tsb + σ1.v dBB) := by rw [h2PB, eTSB, h1h]
  have hC2 : DPCtx n edge weight σ2 := hC1.frame' (h2v vN (by simp [TBVar, MXVar, SMVar]))
    (h2v vZ (by simp [TBVar, MXVar, SMVar])) h2a h2ra
  have hTI2 : σ2.v dTI = t := by
    rw [u12 dTI (by simp [TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar])
      (by simp [TBVar, MXVar, SMVar]), ht]
  have hTSJ2 : σ2.v dTSJ = N.tsj := by
    rw [u12 dTSJ (by simp [TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar])
      (by simp [TBVar, MXVar, SMVar]), hN.tsj]
  have hlb : ∀ bv lv, (bv = vLB ∧ lv = vLL) ∨ (bv = vLB2 ∧ lv = vLL2) →
      ListBelow σ2 bv lv N.H0 := by
    rintro bv lv (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · unfold ListBelow
      rw [u12 vLB (by simp [TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar])
        (by simp [TBVar, MXVar, SMVar]), u12 vLL (by simp [TAVar, SBVar, CandVar, IVar, SMVar,
        SWVar, KVar, CVar, MXVar]) (by simp [TBVar, MXVar, SMVar])]
      exact hN.sb
    · unfold ListBelow
      rw [u12 vLB2 (by simp [TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar])
        (by simp [TBVar, MXVar, SMVar]), u12 vLL2 (by simp [TAVar, SBVar, CandVar, IVar, SMVar,
        SWVar, KVar, CVar, MXVar]) (by simp [TBVar, MXVar, SMVar])]
      exact hN.xb
  refine (runs_tC edge weight _ σ2 m2 hR2 hC2 hD2 hF.vS hF.vX I J hI hJ hF.disj hM2
    (by rw [hPA2, hHP2]; omega) (by rw [hPB2, hHP2]; omega) N.H0
    (hlb vLB vLL (Or.inl ⟨rfl, rfl⟩)) (hlb vLB2 vLL2 (Or.inr ⟨rfl, rfl⟩))
    (by rw [hTSJ2, hTI2]; exact le_trans hF.hj (Nat.le_add_right _ _))
    (by rw [hTSJ2, hTI2, hHP2]; omega)).mono ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, hM3, h3HP, h3m, h3p, h3h, h3v, h3a, h3r, h3ra, h3rh⟩
  rw [hHP2, hPA2, hPB2] at h3m
  rw [hTSJ2, hTI2, hHP2] at h3p h3h
  rw [hHP2] at h3HP
  have hTVJ1 : σ1.v dTVJ = N.tvj := by
    rw [h1v dTVJ (by simp [TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar]), hN.tvj]
  have hTI1 : σ1.v dTI = t := by
    rw [h1v dTI (by simp [TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar]), ht]
  -- the merged bitmap
  have hdisjAB : Disjoint (Finset.univ.filter (fun v : Fin n => σ.h (σ.h (N.tsa + σ1.v dBA) + v.val) = 1))
      (Finset.univ.filter (fun v : Fin n => σ.h (σ.h (N.tsb + σ1.v dBB) + v.val) = 1)) := by
    have hA' := tA1.1.1
    have hB' := tB1.1.1
    exact Finset.disjoint_of_subset_left hA' (Finset.disjoint_of_subset_right hB' hF.split.dAB)
  obtain ⟨hmerge, hmle⟩ := merge_bmSet σ.h _ _ J tA2 tB2 hdisjAB
  -- correctness of the entry
  have hentry := dp_entry_correct edge weight N.W N.WA N.WB N.lS N.lX N.lA N.lB hF.split hF.node
    hF.disj (fun t' => σ.rh (N.tva + t')) (fun t' => σ.rh (N.tvb + t'))
    (fun t' => σ.h (N.tsa + t')) (fun t' => σ.h (N.tsb + t')) σ.h
    (fun t' ht' => (hN.tabA t' ht').1) (fun t' ht' => (hN.tabB t' ht').1) I hI bs b2 (by
      intro s' hs' hok'
      have := b6 s' hs' hok'
      rw [b3] at this
      have hrh : D.rh = σ.rh := hD.rh.symm
      simp only [SData.value, SData.marks] at this
      rw [hrh] at this
      exact this)
  have hval : σ3.rh (N.tvj + t) = ∑ v ∈ toFin n N.lX ∩ (I ∪ J), weight v +
      σ.rh (N.tva + idxOf n N.lA (I ∪ J)) + σ.rh (N.tvb + idxOf n N.lB (I ∪ J)) := by
    rw [h3rh, h2rh, hTVJ1, hTI1, Function.update_self, b3]
    simp only [SData.value, SData.marks]
    rw [show D.rh = σ.rh from hD.rh.symm]
  have hbm : bmSetH n σ3.h (σ3.h (N.tsj + t)) = J ∪ bmSetH n σ.h (σ.h (N.tsa + idxOf n N.lA (I ∪ J))) ∪
      bmSetH n σ.h (σ.h (N.tsb + idxOf n N.lB (I ∪ J))) := by
    rw [h3p]
    have e1 : bmSetH n σ3.h (σ.v vHP) =
        Finset.univ.filter (fun v : Fin n => mergeVal n σ.h (σ.h (N.tsa + σ1.v dBA))
          (σ.h (N.tsb + σ1.v dBB)) J v.val = 1) := by
      ext v; simp only [bmSetH, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [h3m v.val v.isLt, hσ2h]
    rw [e1, hmerge, b4, b5]
    rfl
  refine ⟨?_, σ3, hR3, ?_, ?_, ?_, h3HP, ?_, ?_, hM3, ?_, ?_, ?_⟩
  · simp only at hk3
    omega
  · rw [hval, hbm]; exact hentry
  · intro v hv; rw [h3p, h3m v hv, hσ2h]; exact hmle v hv
  · exact h3p
  · intro j hj hne; rw [h3h j hj hne, hσ2h]
  · intro j hj
    rw [h3rh, h2rh, hTVJ1, hTI1, Function.update_of_ne hj, h1rh]
  · intro x hx
    rw [h3v x (fun h => hx (Or.inr (Or.inr h))),
      u12 x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr (Or.inl h)))]
  · intro A hA; rw [h3a A hA, h2a A hA, h1a A hA]
  · rw [h3ra, h2ra, h1ra]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

/-- Entries `t' < t` of the node's table are correct. -/
def PrefixOK (N : NData n) (HP0 : ℕ) (σ : AState) (t : ℕ) : Prop :=
  ∀ t' < t, DP.EntryOK (theG n edge) weight N.W (decodeSet n N.lS t') (σ.rh (N.tvj + t'))
      (bmSetH n σ.h (σ.h (N.tsj + t'))) ∧
    (∀ v < n, σ.h (σ.h (N.tsj + t') + v) ≤ 1) ∧ HP0 ≤ σ.h (N.tsj + t') ∧
    σ.h (N.tsj + t') + n ≤ σ.v vHP

theorem NRep.update (N : NData n) {σ σ' : AState} (hN : NRep edge weight N σ)
    (hv : ∀ x, (x = vLB ∨ x = vLL ∨ x = vLB2 ∨ x = vLL2 ∨ x = dSLA ∨ x = dSLLA ∨ x = dSLB ∨
      x = dSLLB ∨ x = dTVA ∨ x = dTVB ∨ x = dTSA ∨ x = dTSB ∨ x = dTVJ ∨ x = dTSJ ∨ x = dPWX) →
      σ'.v x = σ.v x)
    (hh : ∀ j < N.H0, σ'.h j = σ.h j) (hrh : ∀ j < N.R0, σ'.rh j = σ.rh j) :
    NRep edge weight ({ N with rh := σ'.rh } : NData n) σ' := by
  have hS := hN.s
  have hhS : ∀ bv lv, ListBelow σ bv lv N.H0 → σ'.v bv = σ.v bv → σ'.v lv = σ.v lv →
      heapList σ' (σ'.v bv) (σ'.v lv) = heapList σ (σ.v bv) (σ.v lv) := by
    intro bv lv hb e1 e2
    rw [e1, e2]; unfold heapList; apply List.map_congr_left
    intro k hk; simp at hk; unfold ListBelow at hb; exact hh _ (by omega)
  have e : ∀ x, (x = vLB ∨ x = vLL ∨ x = vLB2 ∨ x = vLL2 ∨ x = dSLA ∨ x = dSLLA ∨ x = dSLB ∨
      x = dSLLB ∨ x = dTVA ∨ x = dTVB ∨ x = dTSA ∨ x = dTSB ∨ x = dTVJ ∨ x = dTSJ ∨ x = dPWX) →
      σ'.v x = σ.v x := hv
  exact
    { s := ⟨by rw [hhS _ _ hN.sb (e _ (by simp)) (e _ (by simp))]; exact hS.lS,
            by rw [hhS _ _ hN.xb (e _ (by simp)) (e _ (by simp))]; exact hS.lX,
            by rw [hhS _ _ hN.ab (e _ (by simp)) (e _ (by simp))]; exact hS.lA,
            by rw [hhS _ _ hN.bb (e _ (by simp)) (e _ (by simp))]; exact hS.lB,
            by rw [e _ (by simp)]; exact hS.tva, by rw [e _ (by simp)]; exact hS.tvb, rfl⟩
      tsa := by rw [e _ (by simp)]; exact hN.tsa
      tsb := by rw [e _ (by simp)]; exact hN.tsb
      tvj := by rw [e _ (by simp)]; exact hN.tvj
      tsj := by rw [e _ (by simp)]; exact hN.tsj
      pwx := by rw [e _ (by simp)]; exact hN.pwx
      sb := by unfold ListBelow; rw [e vLB (by simp), e vLL (by simp)]; exact hN.sb
      xb := by unfold ListBelow; rw [e vLB2 (by simp), e vLL2 (by simp)]; exact hN.xb
      ab := by unfold ListBelow; rw [e dSLA (by simp), e dSLLA (by simp)]; exact hN.ab
      bb := by unfold ListBelow; rw [e dSLB (by simp), e dSLLB (by simp)]; exact hN.bb
      tabA := hN.tabA.mono edge weight hh hrh
      tabB := hN.tabB.mono edge weight hh hrh }

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

theorem NFacts.withRh {N : NData n} (hF : NFacts edge N) (r : ℕ → ℝ) :
    NFacts edge ({ N with rh := r } : NData n) :=
  ⟨hF.vS, hF.vX, hF.vA, hF.vB, hF.disj, hF.split, hF.node, hF.hj, hF.rj⟩

def tBodyCost (N : NData n) : ℕ :=
  2 ^ N.lX.length * (N.lX.length * (16 * (N.lS.length + N.lX.length) + 20) +
    14 * (N.lA.length + N.lB.length) + 50 * N.lX.length + 83) + 15 * n +
    60 * (N.lS.length + N.lX.length) + 70

theorem runs_tLoop (N : NData n) (hF : NFacts edge N) (σ : AState) (m : Mem)
    (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ) (hN : NRep edge weight N σ)
    (hM : MarkRep n σ ∅) (hPW : σ.v dPW = 2 ^ N.lS.length)
    (hH0 : N.H0 = N.tsj) (hR0 : N.R0 = N.tvj) (hHP0 : N.tsj + 2 ^ N.lS.length ≤ σ.v vHP) :
    Runs ((layout n).forUpA dTI dPW (tBody n)) m (fun m' k =>
      k ≤ 2 ^ N.lS.length * (tBodyCost N + 3) + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧
        PrefixOK edge weight N (σ.v vHP) σ' (2 ^ N.lS.length) ∧
        σ'.v vHP = σ.v vHP + n * 2 ^ N.lS.length ∧
        (∀ j < N.H0, σ'.h j = σ.h j) ∧ (∀ j < N.R0, σ'.rh j = σ.rh j) ∧ MarkRep n σ' ∅ ∧
        (∀ x, ¬ TBodyVar x → x ≠ dTI → σ'.v x = σ.v x) ∧ (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧
        σ'.ra = σ.ra) := by
  have hL := layout_wf n
  set HP0 := σ.v vHP
  set c := tBodyCost N + 3
  have hTBV : ∀ x, (x = vLB ∨ x = vLL ∨ x = vLB2 ∨ x = vLL2 ∨ x = dSLA ∨ x = dSLLA ∨ x = dSLB ∨
      x = dSLLB ∨ x = dTVA ∨ x = dTVB ∨ x = dTSA ∨ x = dTSB ∨ x = dTVJ ∨ x = dTSJ ∨ x = dPWX) →
      ¬ TBodyVar x ∧ x ≠ dTI := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> refine ⟨?_, by decide⟩ <;>
      simp [TBodyVar, TAVar, TBVar, TCVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar,
        BVar, CXVar]
  have := runs_forUpA hL dTI dPW (tBody n)
    (fun t σ' acc => acc ≤ 1 + c * t ∧ NRep edge weight ({ N with rh := σ'.rh } : NData n) σ' ∧
      DPCtx n edge weight σ' ∧ MarkRep n σ' ∅ ∧ PrefixOK edge weight N HP0 σ' t ∧
      σ'.v vHP = HP0 + n * t ∧ (∀ j < N.H0, σ'.h j = σ.h j) ∧ (∀ j < N.R0, σ'.rh j = σ.rh j) ∧
      (∀ x, ¬ TBodyVar x → x ≠ dTI → σ'.v x = σ.v x) ∧ (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧
      σ'.ra = σ.ra)
    (fun m' acc => acc ≤ 2 ^ N.lS.length * c + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧
        PrefixOK edge weight N HP0 σ' (2 ^ N.lS.length) ∧
        σ'.v vHP = HP0 + n * 2 ^ N.lS.length ∧
        (∀ j < N.H0, σ'.h j = σ.h j) ∧ (∀ j < N.R0, σ'.rh j = σ.rh j) ∧ MarkRep n σ' ∅ ∧
        (∀ x, ¬ TBodyVar x → x ≠ dTI → σ'.v x = σ.v x) ∧ (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧
        σ'.ra = σ.ra)
    (2 ^ N.lS.length) (writable n dTI (by decide) (by decide)) (nv_lt n dPW (by decide)) (by decide)
    (by
      intro t σ' acc c' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine ⟨h1, ?_, h3.frame (by simp) (by simp) (by simp) (by simp), fun v => by
        simp only [AState.setV_a]; exact h4 v, ?_, by simp [Function.update_of_ne (show vHP ≠ dTI
        by decide), h6], h7, h8, fun x hx hx' => by simp [Function.update_of_ne hx', h9 x hx hx'],
        h10, h11⟩
      · have := h2.update edge weight _ (σ' := σ'.setV dTI c') (fun x hx => by
          simp [Function.update_of_ne (hTBV x hx).2]) (fun _ _ => rfl) (fun _ _ => rfl)
        simpa using this
      · intro t' ht'
        obtain ⟨a1, a2, a3, a4⟩ := h5 t' ht'
        exact ⟨a1, a2, a3, by simpa [Function.update_of_ne (show vHP ≠ dTI by decide)] using a4⟩)
    (by
      intro t σ' m' acc ht hR' htv hPWv ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      refine (runs_tBody edge weight _ (hF.withRh edge σ'.rh) σ' m' hR' h3 h2 h4 t htv ht
        (by rw [h6]; simp only; omega) (by rw [h6, hH0]; omega)).mono ?_
      rintro m'' k ⟨hk, σ'', hR'', e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
      simp only at e1 e2 e3 e5 e6 hk
      have hHPt : σ'.v vHP = HP0 + n * t := h6
      have hTI'' : σ''.v dTI = t := by
        rw [e8 dTI (by simp [TBodyVar, TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar,
          TBVar, TCVar, BVar, CXVar]), htv]
      have hPW'' : σ''.v dPW = 2 ^ N.lS.length := by
        rw [e8 dPW (by simp [TBodyVar, TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar, CVar, MXVar,
          TBVar, TCVar, BVar, CXVar]), hPWv]
      have hlow : ∀ j < N.H0, σ''.h j = σ'.h j := fun j hj =>
        e5 j (by rw [hHPt]; omega) (by omega)
      have hlowr : ∀ j < N.R0, σ''.rh j = σ'.rh j := fun j hj => e6 j (by omega)
      have hNV : ∀ x, ¬ TBodyVar x → σ''.v x = σ'.v x := e8
      refine ⟨σ'', hR'', hTI'', hPW'', ?_, ?_, ?_, e7, ?_, by rw [e4, hHPt]; ring,
        fun j hj => by rw [hlow j hj, h7 j hj], fun j hj => by rw [hlowr j hj, h8 j hj],
        fun x hx hx' => by rw [hNV x hx, h9 x hx hx'], fun A hA => by rw [e9 A hA, h10 A hA],
        by rw [e10, h11]⟩
      · have : c * (t + 1) = c * t + c := by ring
        have hc : c = tBodyCost N + 3 := rfl
        unfold tBodyCost at hc
        omega
      · have := h2.update edge weight _ (σ' := σ'') (fun x hx => hNV x (hTBV x hx).1)
          hlow hlowr
        simpa using this
      · exact h3.frame' (hNV vN (by simp [TBodyVar, TAVar, SBVar, CandVar, IVar, SMVar, SWVar, KVar,
          CVar, MXVar, TBVar, TCVar, BVar, CXVar])) (hNV vZ (by simp [TBodyVar, TAVar, SBVar, CandVar,
          IVar, SMVar, SWVar, KVar, CVar, MXVar, TBVar, TCVar, BVar, CXVar])) e9 e10
      · intro t' ht'
        by_cases htt : t' = t
        · subst htt
          refine ⟨e1, e2, by rw [e3, hHPt]; omega, by rw [e3, e4]⟩
        · obtain ⟨a1, a2, a3, a4⟩ := h5 t' (by omega)
          have hptr : σ''.h (N.tsj + t') = σ'.h (N.tsj + t') :=
            e5 _ (by rw [hHPt]; omega) (by omega)
          have hbits : ∀ v < n, σ''.h (σ'.h (N.tsj + t') + v) = σ'.h (σ'.h (N.tsj + t') + v) :=
            fun v hv => e5 _ (by omega) (by omega)
          have hbm : bmSetH n σ''.h (σ''.h (N.tsj + t')) = bmSetH n σ'.h (σ'.h (N.tsj + t')) := by
            rw [hptr]; ext v; simp only [bmSetH, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hbits v.val v.isLt]
          refine ⟨by rw [e6 _ (by omega), hbm]; exact a1,
            fun v hv => by rw [hptr, hbits v hv]; exact a2 v hv, by rw [hptr]; exact a3,
            by rw [hptr, e4]; omega⟩)
    (by
      rintro σ' m' acc hR' _ _ ⟨h1, -, -, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨by have : c * 2 ^ N.lS.length = 2 ^ N.lS.length * c := Nat.mul_comm _ _; omega,
        σ', hR', h5, h6, h7, h8, h4, h9, h10, h11⟩)
    σ m 0 hR hPW
    ⟨by omega, by rw [show σ.rh = N.rh from hN.s.rh]; exact hN, hC, hM, fun t' ht' => absurd ht' (by omega), by simp [HP0],
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/DPNode5.lean =====
section
/-! # Loading a node, allocating its table -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def loadA (n : ℕ) : Stmt :=
  let L := layout n
  L.geta vLB aNSB dJN ;; L.geta vLL aNSL dJN ;; L.geta vLB2 aNXB dJN ;; L.geta vLL2 aNXL dJN ;;
  L.geta dCA aNCA dJN ;; L.geta dCB aNCB dJN

def loadB (n : ℕ) : Stmt :=
  let L := layout n
  L.geta dTVA aNTV dCA ;; L.geta dTSA aNTS dCA ;; L.geta dTVB aNTV dCB ;; L.geta dTSB aNTS dCB ;;
  L.geta dSLA aNSB dCA ;; L.geta dSLLA aNSL dCA ;; L.geta dSLB aNSB dCB ;; L.geta dSLLB aNSL dCB

def loadC (n : ℕ) : Stmt :=
  let L := layout n
  L.geta dPW aPOW2 vLL ;; L.geta dPWX aPOW2 vLL2 ;;
  L.seta aNTV dJN vRHP ;; L.seta aNTS dJN vHP ;; L.movv dTVJ vRHP ;; L.movv dTSJ vHP ;;
  L.addv vRHP vRHP dPW ;; L.addv vHP vHP dPW

def nodeInternal (n : ℕ) : Stmt := loadA n ;; loadB n ;; loadC n ;; (layout n).forUpA dTI dPW (tBody n)

@[simp] theorem asize_node (n A : ℕ) (h1 : 12 ≤ A) (h2 : A ≤ 19) : (layout n).asize A = 2 * n + 2 := by
  simp only [layout, asize]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by unfold NA; omega)]
  unfold hsize
  rw [if_neg (by unfold aPATCH aPOW; omega), if_neg (by unfold aADJ aNB; omega), if_pos (Or.inl ⟨h1, h2⟩)]

def LAVar (x : ℕ) : Prop :=
  x = vLB ∨ x = vLL ∨ x = vLB2 ∨ x = vLL2 ∨ x = dCA ∨ x = dCB

theorem runs_loadA (n : ℕ) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hj : σ.v dJN < 2 * n + 2) :
    Runs (loadA n) m (fun m' k => k = 12 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v vLB = σ.a aNSB (σ.v dJN) ∧ σ'.v vLL = σ.a aNSL (σ.v dJN) ∧
      σ'.v vLB2 = σ.a aNXB (σ.v dJN) ∧ σ'.v vLL2 = σ.a aNXL (σ.v dJN) ∧
      σ'.v dCA = σ.a aNCA (σ.v dJN) ∧ σ'.v dCB = σ.a aNCB (σ.v dJN) ∧
      (∀ x, ¬ LAVar x → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧
      σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  have hb : ∀ A, 12 ≤ A → A ≤ 19 → σ.v dJN < (layout n).asize A := fun A h1 h2 => by
    rw [asize_node n A h1 h2]; exact hj
  unfold loadA
  refine (runs_geta hL hR (writable n vLB (by decide) (by decide)) (arr_lt n aNSB (by decide))
    (nv_lt n dJN (by decide)) (hb _ (by decide) (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_geta hL hR1 (writable n vLL (by decide) (by decide)) (arr_lt n aNSL (by decide))
    (nv_lt n dJN (by decide)) (by simpa using hb aNSL (by decide) (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_geta hL hR2 (writable n vLB2 (by decide) (by decide)) (arr_lt n aNXB (by decide))
    (nv_lt n dJN (by decide)) (by simpa using hb aNXB (by decide) (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_geta hL hR3 (writable n vLL2 (by decide) (by decide)) (arr_lt n aNXL (by decide))
    (nv_lt n dJN (by decide)) (by simpa using hb aNXL (by decide) (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_geta hL hR4 (writable n dCA (by decide) (by decide)) (arr_lt n aNCA (by decide))
    (nv_lt n dJN (by decide)) (by simpa using hb aNCA (by decide) (by decide))).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine (runs_geta hL hR5 (writable n dCB (by decide) (by decide)) (arr_lt n aNCB (by decide))
    (nv_lt n dJN (by decide)) (by simpa using hb aNCB (by decide) (by decide))).mono ?_
  rintro m6 _ ⟨rfl, hR6⟩
  refine ⟨rfl, _, hR6, by simp, by simp, by simp, by simp, by simp, by simp, ?_, rfl, rfl, rfl, rfl,
    rfl⟩
  intro x hx
  simp only [AState.setV_v]
  rw [Function.update_of_ne (fun e => hx (by simp [e, LAVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LAVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LAVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LAVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LAVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LAVar]))]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def LBVar (x : ℕ) : Prop :=
  x = dTVA ∨ x = dTSA ∨ x = dTVB ∨ x = dTSB ∨ x = dSLA ∨ x = dSLLA ∨ x = dSLB ∨ x = dSLLB

theorem runs_loadB (n : ℕ) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hA : σ.v dCA < 2 * n + 2) (hB : σ.v dCB < 2 * n + 2) :
    Runs (loadB n) m (fun m' k => k = 16 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v dTVA = σ.a aNTV (σ.v dCA) ∧ σ'.v dTSA = σ.a aNTS (σ.v dCA) ∧
      σ'.v dTVB = σ.a aNTV (σ.v dCB) ∧ σ'.v dTSB = σ.a aNTS (σ.v dCB) ∧
      σ'.v dSLA = σ.a aNSB (σ.v dCA) ∧ σ'.v dSLLA = σ.a aNSL (σ.v dCA) ∧
      σ'.v dSLB = σ.a aNSB (σ.v dCB) ∧ σ'.v dSLLB = σ.a aNSL (σ.v dCB) ∧
      (∀ x, ¬ LBVar x → σ'.v x = σ.v x) ∧ σ'.a = σ.a ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧
      σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  have hbA : ∀ A, 12 ≤ A → A ≤ 19 → σ.v dCA < (layout n).asize A := fun A h1 h2 => by
    rw [asize_node n A h1 h2]; exact hA
  have hbB : ∀ A, 12 ≤ A → A ≤ 19 → σ.v dCB < (layout n).asize A := fun A h1 h2 => by
    rw [asize_node n A h1 h2]; exact hB
  unfold loadB
  refine (runs_geta hL hR (writable n dTVA (by decide) (by decide)) (arr_lt n aNTV (by decide))
    (nv_lt n dCA (by decide)) (hbA _ (by decide) (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_geta hL hR1 (writable n dTSA (by decide) (by decide)) (arr_lt n aNTS (by decide))
    (nv_lt n dCA (by decide)) (by simpa using hbA aNTS (by decide) (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_geta hL hR2 (writable n dTVB (by decide) (by decide)) (arr_lt n aNTV (by decide))
    (nv_lt n dCB (by decide)) (by simpa using hbB aNTV (by decide) (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_geta hL hR3 (writable n dTSB (by decide) (by decide)) (arr_lt n aNTS (by decide))
    (nv_lt n dCB (by decide)) (by simpa using hbB aNTS (by decide) (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_geta hL hR4 (writable n dSLA (by decide) (by decide)) (arr_lt n aNSB (by decide))
    (nv_lt n dCA (by decide)) (by simpa using hbA aNSB (by decide) (by decide))).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine (runs_geta hL hR5 (writable n dSLLA (by decide) (by decide)) (arr_lt n aNSL (by decide))
    (nv_lt n dCA (by decide)) (by simpa using hbA aNSL (by decide) (by decide))).then ?_
  rintro m6 _ ⟨rfl, hR6⟩
  refine (runs_geta hL hR6 (writable n dSLB (by decide) (by decide)) (arr_lt n aNSB (by decide))
    (nv_lt n dCB (by decide)) (by simpa using hbB aNSB (by decide) (by decide))).then ?_
  rintro m7 _ ⟨rfl, hR7⟩
  refine (runs_geta hL hR7 (writable n dSLLB (by decide) (by decide)) (arr_lt n aNSL (by decide))
    (nv_lt n dCB (by decide)) (by simpa using hbB aNSL (by decide) (by decide))).mono ?_
  rintro m8 _ ⟨rfl, hR8⟩
  refine ⟨rfl, _, hR8, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  intro x hx
  simp only [AState.setV_v]
  rw [Function.update_of_ne (fun e => hx (by simp [e, LBVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LBVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LBVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LBVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LBVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LBVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LBVar])),
    Function.update_of_ne (fun e => hx (by simp [e, LBVar]))]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def LCVar (x : ℕ) : Prop := x = dPW ∨ x = dPWX ∨ x = dTVJ ∨ x = dTSJ ∨ x = vRHP ∨ x = vHP

theorem runs_loadC (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : DPCtx n edge weight σ)
    (hj : σ.v dJN < 2 * n + 2) (hS : σ.v vLL ≤ n) (hX : σ.v vLL2 ≤ n) :
    Runs (loadC n) m (fun m' k => k = 12 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      σ'.v dPW = 2 ^ σ.v vLL ∧ σ'.v dPWX = 2 ^ σ.v vLL2 ∧
      σ'.v dTVJ = σ.v vRHP ∧ σ'.v dTSJ = σ.v vHP ∧
      σ'.v vRHP = σ.v vRHP + 2 ^ σ.v vLL ∧ σ'.v vHP = σ.v vHP + 2 ^ σ.v vLL ∧
      σ'.a aNTV = Function.update (σ.a aNTV) (σ.v dJN) (σ.v vRHP) ∧
      σ'.a aNTS = Function.update (σ.a aNTS) (σ.v dJN) (σ.v vHP) ∧
      (∀ A, A ≠ aNTV → A ≠ aNTS → σ'.a A = σ.a A) ∧
      (∀ x, ¬ LCVar x → σ'.v x = σ.v x) ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧
      σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  have hZ := hC.Z
  unfold loadC
  refine (runs_geta hL hR (writable n dPW (by decide) (by decide)) (arr_lt n aPOW2 (by decide))
    (nv_lt n vLL (by decide)) (by simp; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_geta hL hR1 (writable n dPWX (by decide) (by decide)) (arr_lt n aPOW2 (by decide))
    (nv_lt n vLL2 (by decide)) (by simp; omega)).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_seta hL hR2 (arr_lt n aNTV (by decide)) (nv_lt n dJN (by decide))
    (nv_lt n vRHP (by decide)) (by simp [asize_node n aNTV (by decide) (by decide)]; exact hj)).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_seta hL hR3 (arr_lt n aNTS (by decide)) (nv_lt n dJN (by decide))
    (nv_lt n vHP (by decide)) (by simp [asize_node n aNTS (by decide) (by decide)]; exact hj)).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_movv hR4 (by simp [hZ]) (writable n dTVJ (by decide) (by decide))
    (nv_lt n vRHP (by decide))).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine (runs_movv hR5 (by simp [hZ]) (writable n dTSJ (by decide) (by decide))
    (nv_lt n vHP (by decide))).then ?_
  rintro m6 _ ⟨rfl, hR6⟩
  refine (runs_addv hL hR6 (writable n vRHP (by decide) (by decide)) (nv_lt n vRHP (by decide))
    (nv_lt n dPW (by decide))).then ?_
  rintro m7 _ ⟨rfl, hR7⟩
  refine (runs_addv hL hR7 (writable n vHP (by decide) (by decide)) (nv_lt n vHP (by decide))
    (nv_lt n dPW (by decide))).mono ?_
  rintro m8 _ ⟨rfl, hR8⟩
  refine ⟨rfl, _, hR8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · simp [Function.update_apply, hC.pow _ (show σ.v vLL ≤ n + 1 by omega)]
  · simp [Function.update_apply, hC.pow _ (show σ.v vLL2 ≤ n + 1 by omega)]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply, hC.pow _ (show σ.v vLL ≤ n + 1 by omega)]
  · simp [Function.update_apply, hC.pow _ (show σ.v vLL ≤ n + 1 by omega)]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro A h1 h2; simp [Function.update_of_ne h1, Function.update_of_ne h2]
  · intro x hx
    simp only [AState.setA_v, AState.setV_v]
    rw [Function.update_of_ne (fun e => hx (by simp [e, LCVar])),
      Function.update_of_ne (fun e => hx (by simp [e, LCVar])),
      Function.update_of_ne (fun e => hx (by simp [e, LCVar])),
      Function.update_of_ne (fun e => hx (by simp [e, LCVar])),
      Function.update_of_ne (fun e => hx (by simp [e, LCVar])),
      Function.update_of_ne (fun e => hx (by simp [e, LCVar]))]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

theorem DPCtx.frame3 {σ σ' : AState} (hC : DPCtx n edge weight σ) (hN : σ'.v vN = σ.v vN)
    (hZ : σ'.v vZ = σ.v vZ) (hP : σ'.a aPOW2 = σ.a aPOW2) (hA : σ'.a aADJ = σ.a aADJ)
    (hRo : σ'.a aROW = σ.a aROW) (hra : σ'.ra = σ.ra) : DPCtx n edge weight σ' :=
  ⟨by rw [hN, hC.N], by rw [hZ, hC.Z], by rw [hP]; exact hC.pow, by rw [hA]; exact hC.adj,
    by rw [hRo]; exact hC.row, by rw [hra]; exact hC.wt⟩

def tbc (n sl xl al bl : ℕ) : ℕ :=
  2 ^ xl * (xl * (16 * (sl + xl) + 20) + 14 * (al + bl) + 50 * xl + 83) + 15 * n +
    60 * (sl + xl) + 70

theorem tBodyCost_eq (N : NData n) :
    tBodyCost N = tbc n N.lS.length N.lX.length N.lA.length N.lB.length := rfl

def NIVar (x : ℕ) : Prop := LAVar x ∨ LBVar x ∨ LCVar x ∨ TBodyVar x ∨ x = dTI

theorem heapList_len_le {σ : AState} {b l : ℕ} (h : VList n (heapList σ b l)) : l ≤ n := by
  have := h.length_le; rwa [heapList_length] at this

theorem runs_nodeInternal (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hC : DPCtx n edge weight σ) (hM : MarkRep n σ ∅) (Wg : ℕ → Finset (Fin n)) (c : ℕ)
    (hj : σ.v dJN < 2 * n + 2) (hc : c + 1 < 2 * n + 2)
    (hcA : σ.a aNCA (σ.v dJN) = c) (hcB : σ.a aNCB (σ.v dJN) = c + 1)
    (hsplit : DP.SplitOK (theG n edge) (Wg (σ.v dJN)) (toFin n (Slist σ (σ.v dJN)))
      (toFin n (Xlist σ (σ.v dJN))) (Wg c) (toFin n (Slist σ c)) (Wg (c + 1))
      (toFin n (Slist σ (c + 1))))
    (hnode : DP.NodeOK (theG n edge) (Wg (σ.v dJN)) (toFin n (Slist σ (σ.v dJN))))
    (hVS : VList n (Slist σ (σ.v dJN))) (hVX : VList n (Xlist σ (σ.v dJN)))
    (hVA : VList n (Slist σ c)) (hVB : VList n (Slist σ (c + 1)))
    (hbS : Below (σ.a aNSB (σ.v dJN)) (σ.a aNSL (σ.v dJN)) (σ.v vHP))
    (hbX : Below (σ.a aNXB (σ.v dJN)) (σ.a aNXL (σ.v dJN)) (σ.v vHP))
    (hbA : Below (σ.a aNSB c) (σ.a aNSL c) (σ.v vHP))
    (hbB : Below (σ.a aNSB (c + 1)) (σ.a aNSL (c + 1)) (σ.v vHP))
    (htA : TabOK edge weight σ.h σ.rh (Wg c) (Slist σ c) (σ.a aNTV c) (σ.a aNTS c) (σ.v vHP) (σ.v vRHP))
    (htB : TabOK edge weight σ.h σ.rh (Wg (c + 1)) (Slist σ (c + 1)) (σ.a aNTV (c + 1))
      (σ.a aNTS (c + 1)) (σ.v vHP) (σ.v vRHP)) :
    Runs (nodeInternal n) m (fun m' k => k ≤ 42 + 2 ^ (Slist σ (σ.v dJN)).length *
        (tbc n (Slist σ (σ.v dJN)).length (Xlist σ (σ.v dJN)).length (Slist σ c).length
          (Slist σ (c + 1)).length + 3) ∧
      ∃ σ', Rel (layout n) σ' m' ∧
        TabOK edge weight σ'.h σ'.rh (Wg (σ.v dJN)) (Slist σ (σ.v dJN)) (σ.v vRHP) (σ.v vHP)
          (σ'.v vHP) (σ'.v vRHP) ∧
        σ'.a aNTV = Function.update (σ.a aNTV) (σ.v dJN) (σ.v vRHP) ∧
        σ'.a aNTS = Function.update (σ.a aNTS) (σ.v dJN) (σ.v vHP) ∧
        (∀ A, A ≠ aNTV → A ≠ aNTS → A ≠ aMRK → σ'.a A = σ.a A) ∧
        (∀ i < σ.v vHP, σ'.h i = σ.h i) ∧ (∀ i < σ.v vRHP, σ'.rh i = σ.rh i) ∧
        σ.v vHP ≤ σ'.v vHP ∧ σ.v vRHP ≤ σ'.v vRHP ∧ MarkRep n σ' ∅ ∧
        (∀ x, ¬ NIVar x → σ'.v x = σ.v x) ∧ σ'.ra = σ.ra) := by
  have hL := layout_wf n
  set j := σ.v dJN
  unfold nodeInternal
  refine (runs_loadA n σ m hR hj).then ?_
  rintro m1 _ ⟨rfl, σ1, hR1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
  refine (runs_loadB n σ1 m1 hR1 (by rw [a5, hcA]; omega) (by rw [a6, hcB]; omega)).then ?_
  rintro m2 _ ⟨rfl, σ2, hR2, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
  rw [a5, a8, hcA] at b1 b2 b5 b6
  rw [a6, a8, hcB] at b3 b4 b7 b8
  have k12 : ∀ x, ¬ LAVar x → ¬ LBVar x → σ2.v x = σ.v x := fun x h1 h2 => by rw [b9 x h2, a7 x h1]
  have hC2 : DPCtx n edge weight σ2 := hC.frame (k12 vN (by simp [LAVar]) (by simp [LBVar]))
    (k12 vZ (by simp [LAVar]) (by simp [LBVar])) (by rw [b10, a8]) (by rw [b13, a11])
  have e2LL : σ2.v vLL = σ.a aNSL j := by rw [b9 vLL (by simp [LBVar]), a2]
  have e2LL2 : σ2.v vLL2 = σ.a aNXL j := by rw [b9 vLL2 (by simp [LBVar]), a4]
  have hlS : (Slist σ j).length = σ.a aNSL j := heapList_length _ _ _
  have hlX : (Xlist σ j).length = σ.a aNXL j := heapList_length _ _ _
  have hj2 : σ2.v dJN < 2 * n + 2 := by
    rw [k12 dJN (by simp [LAVar]) (by simp [LBVar])]; exact hj
  refine (runs_loadC n edge weight σ2 m2 hR2 hC2 hj2 (by rw [e2LL, ← hlS]; exact hVS.length_le)
    (by rw [e2LL2, ← hlX]; exact hVX.length_le)).then ?_
  rintro m3 _ ⟨rfl, σ3, hR3, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩
  have k3 : ∀ x, ¬ LAVar x → ¬ LBVar x → ¬ LCVar x → σ3.v x = σ.v x := fun x h1 h2 h3 => by
    rw [c10 x h3, k12 x h1 h2]
  have k3a : ∀ x, LAVar x → ¬ LBVar x → ¬ LCVar x → σ3.v x = σ1.v x := fun x _ h2 h3 => by
    rw [c10 x h3, b9 x h2]
  have k3b : ∀ x, LBVar x → ¬ LCVar x → σ3.v x = σ2.v x := fun x _ h3 => c10 x h3
  have h3h : σ3.h = σ.h := by rw [c11, b11, a9]
  have h3rh : σ3.rh = σ.rh := by rw [c14, b14, a12]
  have h3aeq : ∀ A, A ≠ aNTV → A ≠ aNTS → σ3.a A = σ.a A := fun A h1 h2 => by rw [c9 A h1 h2, b10, a8]
  have hC3 : DPCtx n edge weight σ3 := hC.frame3 edge weight (k3 vN (by simp [LAVar]) (by simp [LBVar])
    (by simp [LCVar])) (k3 vZ (by simp [LAVar]) (by simp [LBVar]) (by simp [LCVar]))
    (h3aeq _ (by decide) (by decide)) (h3aeq _ (by decide) (by decide))
    (h3aeq _ (by decide) (by decide)) (by rw [c13, b13, a11])
  let N : NData n := NData.mk (SData.mk (Slist σ j) (Xlist σ j) (Slist σ c) (Slist σ (c + 1))
    (σ.a aNTV c) (σ.a aNTV (c + 1)) σ3.rh) (σ.a aNTS c) (σ.a aNTS (c + 1)) (σ.v vRHP) (σ.v vHP)
    (Wg j) (Wg c) (Wg (c + 1)) (σ.v vHP) (σ.v vRHP)
  have hdisj : Disjoint (toFin n (Slist σ j)) (toFin n (Xlist σ j)) := by
    have hXW : toFin n (Xlist σ j) ⊆ Wg j := by
      rw [hsplit.cover]; intro v hv; simp [hv]
    exact Finset.disjoint_of_subset_right hXW hnode.1
  have hF : NFacts edge N := ⟨hVS, hVX, hVA, hVB, hdisj, hsplit, hnode, le_rfl, le_rfl⟩
  have e3LB : σ3.v vLB = σ.a aNSB j := by
    rw [k3a vLB (by simp [LAVar]) (by simp [LBVar]) (by simp [LCVar]), a1]
  have e3LL : σ3.v vLL = σ.a aNSL j := by
    rw [k3a vLL (by simp [LAVar]) (by simp [LBVar]) (by simp [LCVar]), a2]
  have e3LB2 : σ3.v vLB2 = σ.a aNXB j := by
    rw [k3a vLB2 (by simp [LAVar]) (by simp [LBVar]) (by simp [LCVar]), a3]
  have e3LL2 : σ3.v vLL2 = σ.a aNXL j := by
    rw [k3a vLL2 (by simp [LAVar]) (by simp [LBVar]) (by simp [LCVar]), a4]
  have e3 : ∀ x, LBVar x → σ3.v x = σ2.v x := fun x hx => k3b x hx (by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [LCVar])
  have hNR : NRep edge weight N σ3 :=
    { s := ⟨by rw [e3LB, e3LL, heapList_of_h h3h]; rfl, by rw [e3LB2, e3LL2, heapList_of_h h3h]; rfl,
            by rw [e3 dSLA (by simp [LBVar]), e3 dSLLA (by simp [LBVar]), b5, b6, heapList_of_h h3h]; rfl,
            by rw [e3 dSLB (by simp [LBVar]), e3 dSLLB (by simp [LBVar]), b7, b8, heapList_of_h h3h]; rfl,
            by rw [e3 dTVA (by simp [LBVar]), b1], by rw [e3 dTVB (by simp [LBVar]), b3], rfl⟩
      tsa := by rw [e3 dTSA (by simp [LBVar]), b2]
      tsb := by rw [e3 dTSB (by simp [LBVar]), b4]
      tvj := by rw [c3, k12 vRHP (by simp [LAVar]) (by simp [LBVar])]
      tsj := by rw [c4, k12 vHP (by simp [LAVar]) (by simp [LBVar])]
      pwx := by rw [c2, e2LL2, ← hlX]
      sb := by unfold ListBelow; rw [e3LB, e3LL]; exact hbS
      xb := by unfold ListBelow; rw [e3LB2, e3LL2]; exact hbX
      ab := by
        unfold ListBelow; rw [e3 dSLA (by simp [LBVar]), e3 dSLLA (by simp [LBVar]), b5, b6]; exact hbA
      bb := by
        unfold ListBelow; rw [e3 dSLB (by simp [LBVar]), e3 dSLLB (by simp [LBVar]), b7, b8]; exact hbB
      tabA := by rw [h3h, h3rh]; exact htA
      tabB := by rw [h3h, h3rh]; exact htB }
  have hM3 : MarkRep n σ3 ∅ := by intro v; rw [h3aeq aMRK (by decide) (by decide)]; exact hM v
  have hHP3 : σ3.v vHP = σ.v vHP + 2 ^ (Slist σ j).length := by
    rw [c6, e2LL, ← hlS, k12 vHP (by simp [LAVar]) (by simp [LBVar])]
  have hRHP3 : σ3.v vRHP = σ.v vRHP + 2 ^ (Slist σ j).length := by
    rw [c5, e2LL, ← hlS, k12 vRHP (by simp [LAVar]) (by simp [LBVar])]
  refine (runs_tLoop edge weight N hF σ3 m3 hR3 hC3 hNR hM3 (by rw [c1, e2LL, ← hlS]) rfl rfl
    (by rw [hHP3])).mono ?_
  rintro m4 k4 ⟨hk4, σ4, hR4, hP4, hHP4, hlo4, hlor4, hM4, hv4, ha4, hra4⟩
  have eNS : N.lS = Slist σ j := rfl
  rw [tBodyCost_eq] at hk4
  simp only [eNS, show N.lX = Xlist σ j from rfl, show N.lA = Slist σ c from rfl,
    show N.lB = Slist σ (c + 1) from rfl] at hk4
  rw [eNS] at hHP4
  have hRHP4 : σ4.v vRHP = σ3.v vRHP := hv4 vRHP (by simp [TBodyVar, TAVar, SBVar, CandVar, IVar,
    SMVar, SWVar, KVar, CVar, MXVar, TBVar, TCVar, BVar, CXVar]) (by decide)
  refine ⟨?_, σ4, hR4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hM4, ?_, ?_⟩
  · omega
  · intro t ht
    obtain ⟨p1, p2, p3, p4⟩ := hP4 t ht
    exact ⟨p1, p2, p4, by rw [hHP4, hHP3]; omega, by rw [hRHP4, hRHP3]; omega⟩
  · rw [ha4 aNTV (by decide), c7, k12 dJN (by simp [LAVar]) (by simp [LBVar]),
      k12 vRHP (by simp [LAVar]) (by simp [LBVar]), b10, a8]
  · rw [ha4 aNTS (by decide), c8, k12 dJN (by simp [LAVar]) (by simp [LBVar]),
      k12 vHP (by simp [LAVar]) (by simp [LBVar]), b10, a8]
  · intro A h1 h2 h3; rw [ha4 A h3, h3aeq A h1 h2]
  · intro i hi; rw [hlo4 i hi, h3h]
  · intro i hi; rw [hlor4 i hi, h3rh]
  · rw [hHP4, hHP3]; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · rw [hRHP4, hRHP3]; exact Nat.le_add_right _ _
  · intro x hx
    rw [hv4 x (fun h => hx (Or.inr (Or.inr (Or.inr (Or.inl h))))) (fun e => hx (Or.inr (Or.inr
      (Or.inr (Or.inr e))))), k3 x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr (Or.inl h)))
      (fun h => hx (Or.inr (Or.inr (Or.inl h))))]
  · rw [hra4, c13, b13, a11]

end Solver
end WSL
end

-- ===== from Solutions/WS/DPLeaf.lean =====
section
/-! # Leaf nodes of the dynamic program -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

abbrev vZB : ℕ := 97

def leafBody (n : ℕ) : Stmt :=
  let L := layout n
  L.addv vXd dTVJ dTI ;; L.rzero 4 ;; L.rseth vXd 4 ;; L.addv vXd dTSJ dTI ;; L.seth vXd vZB

def nodeLeaf (n : ℕ) : Stmt :=
  let L := layout n
  L.geta vLL aNSL dJN ;; L.geta dPW aPOW2 vLL ;;
  L.seta aNTV dJN vRHP ;; L.seta aNTS dJN vHP ;; L.movv dTVJ vRHP ;; L.movv dTSJ vHP ;;
  L.addv vRHP vRHP dPW ;; L.addv vHP vHP dPW ;;
  L.forUpA dTI dPW (leafBody n)

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

def NLVar (x : ℕ) : Prop :=
  x = vLL ∨ x = dPW ∨ x = dTVJ ∨ x = dTSJ ∨ x = vRHP ∨ x = vHP ∨ x = dTI ∨ x = vXd

theorem runs_nodeLeaf (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hC : DPCtx n edge weight σ) (hj : σ.v dJN < 2 * n + 2) (W : Finset (Fin n)) (hW : W = ∅)
    (hVS : VList n (Slist σ (σ.v dJN))) (hZB : σ.v vZB + n ≤ σ.v vHP)
    (hZ0 : ∀ v < n, σ.h (σ.v vZB + v) = 0) :
    Runs (nodeLeaf n) m (fun m' k => k ≤ 20 + 10 * 2 ^ (Slist σ (σ.v dJN)).length ∧
      ∃ σ', Rel (layout n) σ' m' ∧
        TabOK edge weight σ'.h σ'.rh W (Slist σ (σ.v dJN)) (σ.v vRHP) (σ.v vHP)
          (σ'.v vHP) (σ'.v vRHP) ∧
        σ'.a aNTV = Function.update (σ.a aNTV) (σ.v dJN) (σ.v vRHP) ∧
        σ'.a aNTS = Function.update (σ.a aNTS) (σ.v dJN) (σ.v vHP) ∧
        (∀ A, A ≠ aNTV → A ≠ aNTS → σ'.a A = σ.a A) ∧
        (∀ i < σ.v vHP, σ'.h i = σ.h i) ∧ (∀ i < σ.v vRHP, σ'.rh i = σ.rh i) ∧
        σ.v vHP ≤ σ'.v vHP ∧ σ.v vRHP ≤ σ'.v vRHP ∧
        (∀ x, ¬ NLVar x → σ'.v x = σ.v x) ∧ σ'.ra = σ.ra) := by
  have hL := layout_wf n
  have hZ := hC.Z
  have hlS : (Slist σ (σ.v dJN)).length = σ.a aNSL (σ.v dJN) := heapList_length _ _ _
  have hlen : σ.a aNSL (σ.v dJN) ≤ n := by rw [← hlS]; exact hVS.length_le
  unfold nodeLeaf
  refine (runs_geta hL hR (writable n vLL (by decide) (by decide)) (arr_lt n aNSL (by decide))
    (nv_lt n dJN (by decide)) (by rw [asize_node n aNSL (by decide) (by decide)]; exact hj)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_geta hL hR1 (writable n dPW (by decide) (by decide)) (arr_lt n aPOW2 (by decide))
    (nv_lt n vLL (by decide)) (by simp; omega)).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_seta hL hR2 (arr_lt n aNTV (by decide)) (nv_lt n dJN (by decide))
    (nv_lt n vRHP (by decide)) (by simp [asize_node n aNTV (by decide) (by decide)]; exact hj)).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_seta hL hR3 (arr_lt n aNTS (by decide)) (nv_lt n dJN (by decide))
    (nv_lt n vHP (by decide)) (by simp [asize_node n aNTS (by decide) (by decide)]; exact hj)).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_movv hR4 (by simp [hZ]) (writable n dTVJ (by decide) (by decide))
    (nv_lt n vRHP (by decide))).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine (runs_movv hR5 (by simp [hZ]) (writable n dTSJ (by decide) (by decide))
    (nv_lt n vHP (by decide))).then ?_
  rintro m6 _ ⟨rfl, hR6⟩
  refine (runs_addv hL hR6 (writable n vRHP (by decide) (by decide)) (nv_lt n vRHP (by decide))
    (nv_lt n dPW (by decide))).then ?_
  rintro m7 _ ⟨rfl, hR7⟩
  refine (runs_addv hL hR7 (writable n vHP (by decide) (by decide)) (nv_lt n vHP (by decide))
    (nv_lt n dPW (by decide))).then ?_
  rintro m8 _ ⟨rfl, hR8⟩
  obtain ⟨σ8, hσ8, hR8⟩ := hR8.gen
  have hpw : σ.a aPOW2 (σ.a aNSL (σ.v dJN)) = 2 ^ (Slist σ (σ.v dJN)).length := by
    rw [hC.pow _ (by omega), hlS]
  have e8 : ∀ x, ¬ (x = vLL ∨ x = dPW ∨ x = dTVJ ∨ x = dTSJ ∨ x = vRHP ∨ x = vHP) →
      σ8.v x = σ.v x := by
    intro x hx; rw [hσ8]; simp only [AState.setV_v, AState.setA_v]
    rw [Function.update_of_ne (fun e => hx (by simp [e])), Function.update_of_ne (fun e => hx (by simp [e])),
      Function.update_of_ne (fun e => hx (by simp [e])), Function.update_of_ne (fun e => hx (by simp [e])),
      Function.update_of_ne (fun e => hx (by simp [e])), Function.update_of_ne (fun e => hx (by simp [e]))]
  have h8PW : σ8.v dPW = 2 ^ (Slist σ (σ.v dJN)).length := by rw [hσ8]; simp [Function.update_apply, hpw]
  have h8TVJ : σ8.v dTVJ = σ.v vRHP := by rw [hσ8]; simp [Function.update_apply]
  have h8TSJ : σ8.v dTSJ = σ.v vHP := by rw [hσ8]; simp [Function.update_apply]
  have h8RHP : σ8.v vRHP = σ.v vRHP + 2 ^ (Slist σ (σ.v dJN)).length := by rw [hσ8]; simp [Function.update_apply, hpw]
  have h8HP : σ8.v vHP = σ.v vHP + 2 ^ (Slist σ (σ.v dJN)).length := by rw [hσ8]; simp [Function.update_apply, hpw]
  have h8NTV : σ8.a aNTV = Function.update (σ.a aNTV) (σ.v dJN) (σ.v vRHP) := by rw [hσ8]; simp
  have h8NTS : σ8.a aNTS = Function.update (σ.a aNTS) (σ.v dJN) (σ.v vHP) := by rw [hσ8]; simp
  have h8a : ∀ A, A ≠ aNTV → A ≠ aNTS → σ8.a A = σ.a A := fun A h1 h2 => by
    rw [hσ8]; simp [Function.update_of_ne h1, Function.update_of_ne h2]
  have h8h : σ8.h = σ.h := by rw [hσ8]; rfl
  have h8rh : σ8.rh = σ.rh := by rw [hσ8]; rfl
  have h8ra : σ8.ra = σ.ra := by rw [hσ8]; rfl
  have h8ZB : σ8.v vZB = σ.v vZB := e8 vZB (by decide)
  have hL8 := layout_wf n
  have := runs_forUpA hL8 dTI dPW (leafBody n)
    (fun t σ' acc => acc ≤ 1 + 10 * t ∧ (∀ t' < t, σ'.rh (σ.v vRHP + t') = 0 ∧
        σ'.h (σ.v vHP + t') = σ.v vZB) ∧
      (∀ i < σ.v vHP, σ'.h i = σ.h i) ∧ (∀ i < σ.v vRHP, σ'.rh i = σ.rh i) ∧
      (∀ x, x ≠ vXd → x ≠ dTI → σ'.v x = σ8.v x) ∧ σ'.a = σ8.a ∧ σ'.ra = σ8.ra)
    (fun m' acc => acc ≤ 10 * 2 ^ (Slist σ (σ.v dJN)).length + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      (∀ t' < 2 ^ (Slist σ (σ.v dJN)).length, σ'.rh (σ.v vRHP + t') = 0 ∧
        σ'.h (σ.v vHP + t') = σ.v vZB) ∧
      (∀ i < σ.v vHP, σ'.h i = σ.h i) ∧ (∀ i < σ.v vRHP, σ'.rh i = σ.rh i) ∧
      (∀ x, x ≠ vXd → x ≠ dTI → σ'.v x = σ8.v x) ∧ σ'.a = σ8.a ∧ σ'.ra = σ8.ra)
    (2 ^ (Slist σ (σ.v dJN)).length) (writable n dTI (by decide) (by decide))
    (nv_lt n dPW (by decide)) (by decide)
    (fun t σ' acc c ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, fun x hx hx' => by
      simp [Function.update_of_ne hx', h5 x hx hx'], h6, h7⟩)
    (by
      intro t σ' m' acc ht hR' htv hPWv ⟨h1, h2, h3, h4, h5, h6, h7⟩
      unfold leafBody
      refine (runs_addv hL8 hR' (writable n vXd (by decide) (by decide)) (nv_lt n dTVJ (by decide))
        (nv_lt n dTI (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1'⟩
      refine (runs_rzero hL8 hR1' (nr_lt n 4 (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2'⟩
      refine (runs_rseth hL8 hR2' (nv_lt n vXd (by decide)) (nr_lt n 4 (by decide))).then ?_
      rintro m3 _ ⟨rfl, hR3'⟩
      refine (runs_addv hL8 hR3' (writable n vXd (by decide) (by decide)) (nv_lt n dTSJ (by decide))
        (nv_lt n dTI (by decide))).then ?_
      rintro m4 _ ⟨rfl, hR4'⟩
      refine (runs_seth hL8 hR4' (nv_lt n vXd (by decide)) (nv_lt n vZB (by decide))).mono ?_
      rintro m5 _ ⟨rfl, hR5'⟩
      have eTVJ : σ'.v dTVJ = σ.v vRHP := by rw [h5 dTVJ (by decide) (by decide), h8TVJ]
      have eTSJ : σ'.v dTSJ = σ.v vHP := by rw [h5 dTSJ (by decide) (by decide), h8TSJ]
      have eZB : σ'.v vZB = σ.v vZB := by rw [h5 vZB (by decide) (by decide), h8ZB]
      refine ⟨_, hR5', by simp [Function.update_apply, htv], by simp [Function.update_apply, hPWv],
        by omega, ?_, ?_, ?_, ?_, by simp [h6], by simp [h7]⟩
      · intro t' ht'
        simp only [AState.setH_rh, AState.setV_rh, AState.setRH_rh, AState.setR_rh, AState.setH_h,
          AState.setV_h, AState.setRH_h, AState.setR_h, AState.setH_v, AState.setV_v, AState.setRH_v,
          AState.setR_v, Function.update_self]
        simp only [Function.update_apply, show ¬ (dTSJ = vXd) from by decide,
          show ¬ (dTI = vXd) from by decide, show ¬ (vZB = vXd) from by decide,
          show ¬ (dTVJ = vXd) from by decide, if_false, eTVJ, eTSJ, eZB, htv]
        by_cases htt : t' = t
        · subst htt; simp
        · have h1' : ¬ (σ.v vRHP + t' = σ.v vRHP + t) := by omega
          have h2' : ¬ (σ.v vHP + t' = σ.v vHP + t) := by omega
          simp only [h1', h2', if_false]
          exact h2 t' (by omega)
      · intro i hi
        simp only [AState.setH_h, AState.setV_h, AState.setRH_h, AState.setR_h, AState.setH_v,
          AState.setV_v, AState.setRH_v, AState.setR_v, Function.update_self]
        simp only [Function.update_apply, show ¬ (dTSJ = vXd) from by decide,
          show ¬ (dTI = vXd) from by decide, if_false, eTSJ, htv]
        rw [if_neg (by omega)]; exact h3 i hi
      · intro i hi
        simp only [AState.setH_rh, AState.setV_rh, AState.setRH_rh, AState.setR_rh, AState.setH_v,
          AState.setV_v, AState.setRH_v, AState.setR_v, Function.update_self]
        simp only [Function.update_apply, show ¬ (dTVJ = vXd) from by decide,
          show ¬ (dTI = vXd) from by decide, if_false, eTVJ, htv]
        rw [if_neg (by omega)]; exact h4 i hi
      · intro x hx hx'
        simp [Function.update_of_ne hx, h5 x hx hx'])
    (fun σ' m' acc hR' _ _ ⟨h1, h2⟩ => ⟨by omega, σ', hR', h2⟩)
    σ8 m8 0 hR8 h8PW ⟨by omega, fun t' ht' => absurd ht' (by omega), fun i _ => by rw [h8h],
      fun i _ => by rw [h8rh], fun _ _ _ => rfl, rfl, rfl⟩
  refine this.mono ?_
  rintro m9 k9 ⟨hk9, σ9, hR9, e1, e2, e3, e4, e5, e6⟩
  have h9HP : σ9.v vHP = σ.v vHP + 2 ^ (Slist σ (σ.v dJN)).length := by
    rw [e4 vHP (by decide) (by decide), h8HP]
  have h9RHP : σ9.v vRHP = σ.v vRHP + 2 ^ (Slist σ (σ.v dJN)).length := by
    rw [e4 vRHP (by decide) (by decide), h8RHP]
  have hbm0 : bmSetH n σ9.h (σ.v vZB) = ∅ := by
    ext v; simp only [bmSetH, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    rw [e2 _ (by omega), hZ0 v.val v.isLt]; omega
  refine ⟨by omega, σ9, hR9, ?_, by rw [e5, h8NTV], by rw [e5, h8NTS], fun A h1 h2 => by
      rw [e5, h8a A h1 h2], e2, e3, by rw [h9HP]; omega, by rw [h9RHP]; omega, ?_, by rw [e6, h8ra]⟩
  · intro t ht
    obtain ⟨z1, z2⟩ := e1 t ht
    rw [z1, z2, hbm0, hW]
    refine ⟨DP.entry_empty weight _, fun v hv => by rw [e2 _ (by omega), hZ0 v hv]; omega,
      by rw [h9HP]; omega, by rw [h9HP]; omega, by rw [h9RHP]; omega⟩
  · intro x hx
    rw [e4 x (fun e => hx (by simp [e, NLVar])) (fun e => hx (by simp [e, NLVar])),
      e8 x (fun h => hx (by rcases h with h | h | h | h | h | h <;> simp [h, NLVar]))]

end Solver
end WSL
end

-- ===== from Solutions/WS/DPDriver.lean =====
section
/-! # The DP driver: process nodes in decreasing order -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

theorem TabOK.bounds {h : ℕ → ℕ} {rh : ℕ → ℝ} {W : Finset (Fin n)} {l : List ℕ} {tv ts H0 R0 H1 R1 : ℕ}
    (hT : TabOK edge weight h rh W l tv ts H0 R0) (hH : H0 ≤ H1) (hR : R0 ≤ R1) :
    TabOK edge weight h rh W l tv ts H1 R1 := by
  intro t ht
  obtain ⟨a, b, c, d, e⟩ := hT t ht
  exact ⟨a, b, by omega, by omega, by omega⟩

def nodeStep (n : ℕ) : Stmt :=
  let L := layout n
  L.decv dJN ;; L.geta vT aNCA dJN ;; .ite (L.cGt vT vZ) (nodeInternal n) (nodeLeaf n)

def dpDriver (n : ℕ) : Stmt :=
  (layout n).movv dJN vNC ;; .loop ((layout n).cGt dJN vZ) (nodeStep n)

/-- Facts frozen from the tree phase. -/
structure Frozen (σt σ : AState) : Prop where
  nsb : σ.a aNSB = σt.a aNSB
  nsl : σ.a aNSL = σt.a aNSL
  nxb : σ.a aNXB = σt.a aNXB
  nxl : σ.a aNXL = σt.a aNXL
  nca : σ.a aNCA = σt.a aNCA
  ncb : σ.a aNCB = σt.a aNCB
  heap : ∀ i < σt.v vHP, σ.h i = σt.h i
  nc : σ.v vNC = σt.v vNC
  hp : σt.v vHP ≤ σ.v vHP

theorem Frozen.slist {σt σ : AState} (hF : Frozen σt σ) (j : ℕ)
    (hb : Below (σt.a aNSB j) (σt.a aNSL j) (σt.v vHP)) : Slist σ j = Slist σt j := by
  unfold Slist heapList
  rw [hF.nsb, hF.nsl]
  apply List.map_congr_left
  intro k hk; simp at hk; unfold Below at hb; exact hF.heap _ (by omega)

theorem Frozen.xlist {σt σ : AState} (hF : Frozen σt σ) (j : ℕ)
    (hb : Below (σt.a aNXB j) (σt.a aNXL j) (σt.v vHP)) : Xlist σ j = Xlist σt j := by
  unfold Xlist heapList
  rw [hF.nxb, hF.nxl]
  apply List.map_congr_left
  intro k hk; simp at hk; unfold Below at hb; exact hF.heap _ (by omega)

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

/-- Driver invariant: nodes `≥ J` have correct tables. -/
structure DInv (σt : AState) (Wg : ℕ → Finset (Fin n)) (σ : AState) (J : ℕ) : Prop where
  ctx : DPCtx n edge weight σ
  mrk : MarkRep n σ ∅
  fr : Frozen σt σ
  jn : σ.v dJN = J
  le : J ≤ σt.v vNC
  zb : σ.v vZB + n ≤ σ.v vHP
  zb0 : ∀ v < n, σ.h (σ.v vZB + v) = 0
  tab : ∀ j, J ≤ j → j < σt.v vNC →
    TabOK edge weight σ.h σ.rh (Wg j) (Slist σt j) (σ.a aNTV j) (σ.a aNTS j) (σ.v vHP) (σ.v vRHP)

/-- What the driver needs from the finished tree. -/
structure TreeDone (Bnd : Prop) (β wx : ℕ) (σt : AState) (Wg : ℕ → Finset (Fin n)) : Prop where
  nc : σt.v vNC ≤ 2 * n + 1
  done : ∀ j < σt.v vNC, NodeDone n edge σt Wg Bnd wx j
  node : ∀ j < σt.v vNC, DP.NodeOK (theG n edge) (Wg j) (toFin n (Slist σt j)) ∧
    VList n (Slist σt j) ∧ Below (σt.a aNSB j) (σt.a aNSL j) (σt.v vHP)
  sizes : Bnd → ∀ j < σt.v vNC, (Slist σt j).length ≤ β

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

theorem tbc_mono {n a b c d a' b' c' d' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') (h4 : d ≤ d') :
    tbc n a b c d ≤ tbc n a' b' c' d' := by
  unfold tbc
  have hp : 2 ^ b ≤ 2 ^ b' := Nat.pow_le_pow_right (by norm_num) h2
  have hq : b * (16 * (a + b) + 20) + 14 * (c + d) + 50 * b + 83 ≤
      b' * (16 * (a' + b') + 20) + 14 * (c' + d') + 50 * b' + 83 := by
    have : b * (16 * (a + b) + 20) ≤ b' * (16 * (a' + b') + 20) :=
      Nat.mul_le_mul h2 (by omega)
    omega
  have := Nat.mul_le_mul hp hq
  omega

def nodeCost (n β wx : ℕ) : ℕ := 50 + 2 ^ β * (tbc n β wx β β + 13)

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

set_option maxHeartbeats 1000000 in
theorem runs_nodeStep {Bnd : Prop} {β wx : ℕ} (σt : AState) (Wg : ℕ → Finset (Fin n))
    (hT : TreeDone edge Bnd β wx σt Wg) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (J : ℕ) (hJ : 0 < J) (hI : DInv edge weight σt Wg σ J) :
    Runs (nodeStep n) m (fun m' k => (Bnd → k ≤ nodeCost n β wx) ∧ ∃ σ', Rel (layout n) σ' m' ∧
      DInv edge weight σt Wg σ' (J - 1)) := by
  have hL := layout_wf n
  have hZ := hI.ctx.Z
  set j := J - 1 with hjdef
  have hjNC : j < σt.v vNC := by have := hI.le; omega
  have hj2 : j < 2 * n + 2 := by have := hT.nc; omega
  unfold nodeStep
  refine (runs_decv hL hR (writable n dJN (by decide) (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have h1J : σ1.v dJN = j := by rw [hσ1]; simp [hI.jn, hjdef]
  have h1v : ∀ x, x ≠ dJN → σ1.v x = σ.v x := fun x hx => by rw [hσ1]; simp [Function.update_of_ne hx]
  refine (runs_geta hL hR1 (writable n vT (by decide) (by decide)) (arr_lt n aNCA (by decide))
    (nv_lt n dJN (by decide)) (by rw [asize_node n aNCA (by decide) (by decide), h1J]; exact hj2)).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have h2v : ∀ x, x ≠ dJN → x ≠ vT → σ2.v x = σ.v x := fun x h1 h2 => by
    rw [hσ2]; simp [Function.update_of_ne h2, h1v x h1]
  have h2J : σ2.v dJN = j := by rw [hσ2]; simp [h1J]
  have h2a : σ2.a = σ.a := by rw [hσ2, hσ1]; rfl
  have h2h : σ2.h = σ.h := by rw [hσ2, hσ1]; rfl
  have h2rh : σ2.rh = σ.rh := by rw [hσ2, hσ1]; rfl
  have h2ra : σ2.ra = σ.ra := by rw [hσ2, hσ1]; rfl
  have h2T : σ2.v vT = σt.a aNCA j := by rw [hσ2]; simp [h1J, hσ1, hI.fr.nca, hI.jn, hjdef]
  have hC2 : DPCtx n edge weight σ2 := hI.ctx.frame (h2v vN (by decide) (by decide))
    (h2v vZ (by decide) (by decide)) h2a h2ra
  have hFr2 : Frozen σt σ2 := ⟨by rw [h2a]; exact hI.fr.nsb, by rw [h2a]; exact hI.fr.nsl,
    by rw [h2a]; exact hI.fr.nxb, by rw [h2a]; exact hI.fr.nxl, by rw [h2a]; exact hI.fr.nca,
    by rw [h2a]; exact hI.fr.ncb, fun i hi => by rw [h2h]; exact hI.fr.heap i hi,
    by rw [h2v vNC (by decide) (by decide)]; exact hI.fr.nc,
    by rw [h2v vHP (by decide) (by decide)]; exact hI.fr.hp⟩
  obtain ⟨hnOK, hnV, hnB⟩ := hT.node j hjNC
  have hS2 : Slist σ2 j = Slist σt j := hFr2.slist j hnB
  -- after processing node j, the invariant follows from the node's postcondition
  have finish : ∀ σ3 m3, Rel (layout n) σ3 m3 →
      TabOK edge weight σ3.h σ3.rh (Wg j) (Slist σt j) (σ.v vRHP) (σ.v vHP) (σ3.v vHP) (σ3.v vRHP) →
      σ3.a aNTV = Function.update (σ.a aNTV) j (σ.v vRHP) →
      σ3.a aNTS = Function.update (σ.a aNTS) j (σ.v vHP) →
      (∀ A, A ≠ aNTV → A ≠ aNTS → A ≠ aMRK → σ3.a A = σ.a A) →
      (∀ i < σ.v vHP, σ3.h i = σ.h i) → (∀ i < σ.v vRHP, σ3.rh i = σ.rh i) →
      σ.v vHP ≤ σ3.v vHP → σ.v vRHP ≤ σ3.v vRHP → MarkRep n σ3 ∅ →
      σ3.v dJN = j → σ3.v vN = σ.v vN → σ3.v vZ = σ.v vZ → σ3.v vNC = σ.v vNC →
      σ3.v vZB = σ.v vZB → σ3.ra = σ.ra →
      DInv edge weight σt Wg σ3 (J - 1) := by
    intro σ3 m3 hR3 htab hNTV hNTS ha hh hrh hHP hRHP hM3 hJ3 hN3 hZ3 hNC3 hZB3 hra3
    refine
      { ctx := hI.ctx.frame3 edge weight hN3 hZ3 (ha _ (by decide) (by decide) (by decide))
          (ha _ (by decide) (by decide) (by decide)) (ha _ (by decide) (by decide) (by decide)) hra3
        mrk := hM3
        fr := ⟨by rw [ha _ (by decide) (by decide) (by decide)]; exact hI.fr.nsb,
          by rw [ha _ (by decide) (by decide) (by decide)]; exact hI.fr.nsl,
          by rw [ha _ (by decide) (by decide) (by decide)]; exact hI.fr.nxb,
          by rw [ha _ (by decide) (by decide) (by decide)]; exact hI.fr.nxl,
          by rw [ha _ (by decide) (by decide) (by decide)]; exact hI.fr.nca,
          by rw [ha _ (by decide) (by decide) (by decide)]; exact hI.fr.ncb,
          fun i hi => by rw [hh i (by have := hI.fr.hp; omega)]; exact hI.fr.heap i hi,
          by rw [hNC3]; exact hI.fr.nc, le_trans hI.fr.hp hHP⟩
        jn := hJ3
        le := by omega
        zb := by rw [hZB3]; have := hI.zb; omega
        zb0 := fun v hv => by rw [hZB3, hh _ (by have := hI.zb; omega)]; exact hI.zb0 v hv
        tab := fun j' h1 h2 => ?_ }
    by_cases hjj : j' = j
    · subst hjj; rw [hNTV, hNTS]; simpa using htab
    · have hj' : J ≤ j' := by omega
      rw [hNTV, hNTS, Function.update_of_ne hjj, Function.update_of_ne hjj]
      exact ((hI.tab j' hj' h2).mono edge weight hh hrh).bounds edge weight hHP hRHP
  have hZ2 : σ2.v vZ = 0 := by rw [h2v vZ (by decide) (by decide), hZ]
  have hHPle : σt.v vHP ≤ σ2.v vHP := hFr2.hp
  apply Runs.ite
  · intro hc
    rw [cGt_eval hL hR2 (nv_lt n vT (by decide)) (nv_lt n vZ (by decide)), hZ2, h2T] at hc
    rcases hT.done j hjNC with ⟨_, _, hNCA⟩ | ⟨c, hcA, hcB, hjc, hc1, hVX, hbX, _, hsp, hXs⟩
    · omega
    have hc1' : c + 1 < σt.v vNC := hc1
    obtain ⟨_, hVA, hbA⟩ := hT.node c (by omega)
    obtain ⟨_, hVB, hbB⟩ := hT.node (c + 1) hc1'
    have hX2 : Xlist σ2 j = Xlist σt j := hFr2.xlist j hbX
    have hSA2 : Slist σ2 c = Slist σt c := hFr2.slist c hbA
    have hSB2 : Slist σ2 (c + 1) = Slist σt (c + 1) := hFr2.slist (c + 1) hbB
    have htA := hI.tab c (by omega) (by omega)
    have htB := hI.tab (c + 1) (by omega) hc1'
    rw [← h2a, ← h2h, ← h2rh, ← h2v vHP (by decide) (by decide), ← h2v vRHP (by decide) (by decide),
      ← hSA2] at htA
    rw [← h2a, ← h2h, ← h2rh, ← h2v vHP (by decide) (by decide), ← h2v vRHP (by decide) (by decide),
      ← hSB2] at htB
    refine (runs_nodeInternal edge weight σ2 m2 hR2 hC2 (by intro v; rw [h2a]; exact hI.mrk v) Wg c
      (by rw [h2J]; exact hj2) (by have := hT.nc; omega)
      (by rw [h2J, hFr2.nca]; exact hcA) (by rw [h2J, hFr2.ncb]; exact hcB)
      (by rw [h2J, hS2, hX2, hSA2, hSB2]; exact hsp) (by rw [h2J, hS2]; exact hnOK)
      (by rw [h2J, hS2]; exact hnV) (by rw [h2J, hX2]; exact hVX) (by rw [hSA2]; exact hVA)
      (by rw [hSB2]; exact hVB)
      (by rw [h2J, hFr2.nsb, hFr2.nsl]; unfold Below at hnB ⊢; omega)
      (by rw [h2J, hFr2.nxb, hFr2.nxl]; unfold Below at hbX ⊢; omega)
      (by rw [hFr2.nsb, hFr2.nsl]; unfold Below at hbA ⊢; omega)
      (by rw [hFr2.nsb, hFr2.nsl]; unfold Below at hbB ⊢; omega) htA htB).mono ?_
    rintro m3 k3 ⟨hk3, σ3, hR3, t1, t2, t3, t4, t5, t6, t7, t8, hM3, hv3, hra3⟩
    rw [h2J, hS2] at t1
    rw [h2J, h2v vRHP (by decide) (by decide), h2a] at t2
    rw [h2J, h2v vHP (by decide) (by decide), h2a] at t3
    rw [h2v vRHP (by decide) (by decide), h2v vHP (by decide) (by decide)] at t1
    have e3 : ∀ x, ¬ NIVar x → x ≠ dJN → x ≠ vT → σ3.v x = σ.v x := fun x h1 h2 h3 => by
      rw [hv3 x h1, h2v x h2 h3]
    refine ⟨fun hB => ?_, σ3, hR3, finish σ3 m3 hR3 t1 t2 t3 (fun A h1 h2 h3 => by
        rw [t4 A h1 h2 h3, h2a]) (fun i hi => by
          rw [t5 i (by rw [h2v vHP (by decide) (by decide)]; exact hi), h2h])
      (fun i hi => by rw [t6 i (by rw [h2v vRHP (by decide) (by decide)]; exact hi), h2rh])
      (by rw [← h2v vHP (by decide) (by decide)]; exact t7)
      (by rw [← h2v vRHP (by decide) (by decide)]; exact t8) hM3
      (by rw [hv3 dJN (by simp [NIVar, LAVar, LBVar, LCVar, TBodyVar, TAVar, SBVar, CandVar, IVar,
        SMVar, SWVar, KVar, CVar, MXVar, TBVar, TCVar, BVar, CXVar]), h2J])
      (e3 vN (by simp [NIVar, LAVar, LBVar, LCVar, TBodyVar, TAVar, SBVar, CandVar, IVar,
        SMVar, SWVar, KVar, CVar, MXVar, TBVar, TCVar, BVar, CXVar]) (by decide) (by decide))
      (e3 vZ (by simp [NIVar, LAVar, LBVar, LCVar, TBodyVar, TAVar, SBVar, CandVar, IVar,
        SMVar, SWVar, KVar, CVar, MXVar, TBVar, TCVar, BVar, CXVar]) (by decide) (by decide))
      (e3 vNC (by simp [NIVar, LAVar, LBVar, LCVar, TBodyVar, TAVar, SBVar, CandVar, IVar,
        SMVar, SWVar, KVar, CVar, MXVar, TBVar, TCVar, BVar, CXVar]) (by decide) (by decide))
      (e3 vZB (by simp [NIVar, LAVar, LBVar, LCVar, TBodyVar, TAVar, SBVar, CandVar, IVar,
        SMVar, SWVar, KVar, CVar, MXVar, TBVar, TCVar, BVar, CXVar]) (by decide) (by decide))
      (by rw [hra3, h2ra])⟩
    have s1 := hT.sizes hB j hjNC
    have s2 := hT.sizes hB c (by omega)
    have s3 := hT.sizes hB (c + 1) hc1'
    have s4 := hXs hB
    rw [h2J, hS2, hX2, hSA2, hSB2] at hk3
    have hm := tbc_mono (n := n) s1 s4 s2 s3
    have hp : 2 ^ (Slist σt j).length ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) s1
    have := Nat.mul_le_mul hp (show tbc n (Slist σt j).length (Xlist σt j).length (Slist σt c).length
      (Slist σt (c + 1)).length + 3 ≤ tbc n β wx β β + 13 by omega)
    unfold nodeCost
    omega
  · intro hc
    rw [cGt_eval hL hR2 (nv_lt n vT (by decide)) (nv_lt n vZ (by decide)), hZ2, h2T] at hc
    rcases hT.done j hjNC with ⟨hW, _, _⟩ | ⟨c, hcA, _, hjc, _⟩
    swap
    · omega
    refine (runs_nodeLeaf edge weight σ2 m2 hR2 hC2 (by rw [h2J]; exact hj2) (Wg j) hW
      (by rw [h2J, hS2]; exact hnV) (by rw [h2v vZB (by decide) (by decide),
        h2v vHP (by decide) (by decide)]; exact hI.zb)
      (fun v hv => by rw [h2v vZB (by decide) (by decide), h2h]; exact hI.zb0 v hv)).mono ?_
    rintro m3 k3 ⟨hk3, σ3, hR3, t1, t2, t3, t4, t5, t6, t7, t8, hv3, hra3⟩
    rw [h2J, hS2, h2v vRHP (by decide) (by decide), h2v vHP (by decide) (by decide)] at t1
    rw [h2J, h2v vRHP (by decide) (by decide), h2a] at t2
    rw [h2J, h2v vHP (by decide) (by decide), h2a] at t3
    have e3 : ∀ x, ¬ NLVar x → x ≠ dJN → x ≠ vT → σ3.v x = σ.v x := fun x h1 h2 h3 => by
      rw [hv3 x h1, h2v x h2 h3]
    refine ⟨fun hB => ?_, σ3, hR3, finish σ3 m3 hR3 t1 t2 t3 (fun A h1 h2 _ => by
        rw [t4 A h1 h2, h2a]) (fun i hi => by
          rw [t5 i (by rw [h2v vHP (by decide) (by decide)]; exact hi), h2h])
      (fun i hi => by rw [t6 i (by rw [h2v vRHP (by decide) (by decide)]; exact hi), h2rh])
      (by rw [← h2v vHP (by decide) (by decide)]; exact t7)
      (by rw [← h2v vRHP (by decide) (by decide)]; exact t8)
      (by intro v; rw [t4 aMRK (by decide) (by decide), h2a]; exact hI.mrk v)
      (by rw [hv3 dJN (by simp [NLVar]), h2J])
      (e3 vN (by simp [NLVar]) (by decide) (by decide)) (e3 vZ (by simp [NLVar]) (by decide) (by decide))
      (e3 vNC (by simp [NLVar]) (by decide) (by decide)) (e3 vZB (by simp [NLVar]) (by decide) (by decide))
      (by rw [hra3, h2ra])⟩
    have s1 := hT.sizes hB j hjNC
    rw [h2J, hS2] at hk3
    have hp : 2 ^ (Slist σt j).length ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) s1
    have : 10 * 2 ^ (Slist σt j).length ≤ 2 ^ β * (tbc n β wx β β + 13) := by
      have := Nat.mul_le_mul hp (show 10 ≤ tbc n β wx β β + 13 by omega)
      linarith
    unfold nodeCost
    omega

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

theorem runs_dpDriver {Bnd : Prop} {β wx : ℕ} (σt : AState) (Wg : ℕ → Finset (Fin n))
    (hT : TreeDone edge Bnd β wx σt Wg) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hC : DPCtx n edge weight σ) (hM : MarkRep n σ ∅) (hFr : Frozen σt σ)
    (hzb : σ.v vZB + n ≤ σ.v vHP) (hzb0 : ∀ v < n, σ.h (σ.v vZB + v) = 0) :
    Runs (dpDriver n) m (fun m' k => (Bnd → k ≤ 2 + (2 * n + 1) * (nodeCost n β wx + 2)) ∧
      ∃ σ', Rel (layout n) σ' m' ∧ DInv edge weight σt Wg σ' 0) := by
  have hL := layout_wf n
  unfold dpDriver
  refine (runs_movv hR hC.Z (writable n dJN (by decide) (by decide)) (nv_lt n vNC (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have h1v : ∀ x, x ≠ dJN → σ1.v x = σ.v x := fun x hx => by rw [hσ1]; simp [Function.update_of_ne hx]
  have hD1 : DInv edge weight σt Wg σ1 (σt.v vNC) :=
    { ctx := hC.frame (h1v vN (by decide)) (h1v vZ (by decide)) (by rw [hσ1]; rfl) (by rw [hσ1]; rfl)
      mrk := by intro v; rw [hσ1]; exact hM v
      fr := ⟨by rw [hσ1]; exact hFr.nsb, by rw [hσ1]; exact hFr.nsl, by rw [hσ1]; exact hFr.nxb,
        by rw [hσ1]; exact hFr.nxl, by rw [hσ1]; exact hFr.nca, by rw [hσ1]; exact hFr.ncb,
        fun i hi => by rw [hσ1]; exact hFr.heap i hi, by rw [h1v vNC (by decide)]; exact hFr.nc,
        by rw [h1v vHP (by decide)]; exact hFr.hp⟩
      jn := by rw [hσ1]; simp [hFr.nc]
      le := le_rfl
      zb := by rw [h1v vZB (by decide), h1v vHP (by decide)]; exact hzb
      zb0 := fun v hv => by rw [h1v vZB (by decide), show σ1.h = σ.h by rw [hσ1]; rfl]; exact hzb0 v hv
      tab := fun j h1 h2 => absurd h2 (by omega) }
  have := Runs.loop' (c := (layout n).cGt dJN vZ) (b := nodeStep n)
    (fun m' a J => ∃ σ', Rel (layout n) σ' m' ∧ DInv edge weight σt Wg σ' J ∧
      (Bnd → a ≤ 1 + (σt.v vNC - J) * (nodeCost n β wx + 2)))
    (Q := fun m' a => (Bnd → a ≤ 2 + (2 * n + 1) * (nodeCost n β wx + 2)) ∧
      ∃ σ', Rel (layout n) σ' m' ∧ DInv edge weight σt Wg σ' 0)
    (by
      rintro m' a J ⟨σ', hR', hD', hA⟩ hc
      rw [cGt_eval hL hR' (nv_lt n dJN (by decide)) (nv_lt n vZ (by decide)), hD'.ctx.Z, hD'.jn] at hc
      refine (runs_nodeStep edge weight σt Wg hT σ' m' hR' J hc hD').mono ?_
      rintro m'' k ⟨hk, σ'', hR'', hD''⟩
      refine ⟨J - 1, by omega, σ'', hR'', hD'', fun hB => ?_⟩
      have h1 := hA hB
      have h2 := hk hB
      have hle := hD'.le
      have : (σt.v vNC - (J - 1)) * (nodeCost n β wx + 2) =
          (σt.v vNC - J) * (nodeCost n β wx + 2) + (nodeCost n β wx + 2) := by
        rw [show σt.v vNC - (J - 1) = σt.v vNC - J + 1 by omega, Nat.succ_mul]
      omega)
    (by
      rintro m' a J ⟨σ', hR', hD', hA⟩ hc
      rw [cGt_eval hL hR' (nv_lt n dJN (by decide)) (nv_lt n vZ (by decide)), hD'.ctx.Z, hD'.jn] at hc
      have hJ0 : J = 0 := by omega
      subst hJ0
      refine ⟨fun hB => ?_, σ', hR', hD'⟩
      have h1 := hA hB
      have hnc := hT.nc
      have : (σt.v vNC - 0) * (nodeCost n β wx + 2) ≤ (2 * n + 1) * (nodeCost n β wx + 2) :=
        Nat.mul_le_mul_right _ (by omega)
      omega)
    (σt.v vNC) m1 1 ⟨σ1, hR1, hD1, fun _ => by simp⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨fun hB => by have := hk hB; omega, h⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/DPPrep.lean =====
section
/-! # Preparing the DP: powers of two, cleared marks, a zero bitmap -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

abbrev pCUR : ℕ := 56
abbrev pK : ℕ := 48
abbrev pM : ℕ := 49

def prepPow (n : ℕ) : Stmt :=
  let L := layout n
  L.setv pCUR 1 ;; L.movv pM vN ;; L.incv pM ;; L.incv pM ;;
  L.forUpA pK pM (L.seta aPOW2 pK pCUR ;; L.addv pCUR pCUR pCUR)

theorem runs_prepPow (n : ℕ) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hN : σ.v vN = n) :
    Runs (prepPow n) m (fun m' k => k ≤ 6 * n + 20 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      (∀ k ≤ n + 1, σ'.a aPOW2 k = 2 ^ k) ∧ (∀ A, A ≠ aPOW2 → σ'.a A = σ.a A) ∧
      (∀ x, x ≠ pCUR → x ≠ pM → x ≠ pK → σ'.v x = σ.v x) ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧
      σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  unfold prepPow
  refine (runs_setv hL hR (writable n pCUR (by decide) (by decide)) 1).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_movv hR1 (by simp [hZ]) (writable n pM (by decide) (by decide))
    (nv_lt n vN (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_incv hL hR2 (writable n pM (by decide) (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_incv hL hR3 (writable n pM (by decide) (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
  have h4M : σ4.v pM = n + 2 := by rw [hσ4]; simp [Function.update_apply, hN]
  have h4C : σ4.v pCUR = 1 := by rw [hσ4]; simp [Function.update_apply]
  have h4v : ∀ x, x ≠ pCUR → x ≠ pM → σ4.v x = σ.v x := fun x h1 h2 => by
    rw [hσ4]; simp [Function.update_apply, h1, h2]
  have := runs_forUpA hL pK pM ((layout n).seta aPOW2 pK pCUR ;; (layout n).addv pCUR pCUR pCUR)
    (fun j σ' acc => acc ≤ 5 + 6 * j ∧ σ'.v pCUR = 2 ^ j ∧ (∀ k < j, σ'.a aPOW2 k = 2 ^ k) ∧
      (∀ A, A ≠ aPOW2 → σ'.a A = σ.a A) ∧ (∀ x, x ≠ pCUR → x ≠ pM → x ≠ pK → σ'.v x = σ.v x) ∧
      σ'.h = σ.h ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    (fun m' acc => acc ≤ 6 * n + 20 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      (∀ k ≤ n + 1, σ'.a aPOW2 k = 2 ^ k) ∧ (∀ A, A ≠ aPOW2 → σ'.a A = σ.a A) ∧
      (∀ x, x ≠ pCUR → x ≠ pM → x ≠ pK → σ'.v x = σ.v x) ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧
      σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    (n + 2) (writable n pK (by decide) (by decide)) (nv_lt n pM (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, by simp [Function.update_of_ne
      (show pCUR ≠ pK by decide), h2], h3, h4, fun x a b d => by simp [Function.update_of_ne d,
      h5 x a b d], h6⟩)
    (by
      intro j σ' m' acc hj hR' hjv hMv ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine (runs_seta hL hR' (arr_lt n aPOW2 (by decide)) (nv_lt n pK (by decide))
        (nv_lt n pCUR (by decide)) (by simp [hjv]; omega)).then ?_
      rintro m1 _ ⟨rfl, hR1'⟩
      refine (runs_addv hL hR1' (writable n pCUR (by decide) (by decide)) (nv_lt n pCUR (by decide))
        (nv_lt n pCUR (by decide))).mono ?_
      rintro m2 _ ⟨rfl, hR2'⟩
      refine ⟨_, hR2', by simp [Function.update_apply, hjv], by simp [Function.update_apply, hMv],
        by omega, by simp [h2, pow_succ]; ring, ?_, ?_, ?_, by simp [h6], by simp [h7], by simp [h8],
        by simp [h9]⟩
      · intro k hk
        simp only [AState.setV_a, AState.setA_a, Function.update_self]
        by_cases hkj : k = j
        · subst hkj; simp [hjv, h2]
        · rw [Function.update_of_ne (by rw [hjv]; exact hkj)]; exact h3 k (by omega)
      · intro A hA; simp [Function.update_of_ne hA, h4 A hA]
      · intro x a b d; simp [Function.update_of_ne a, h5 x a b d])
    (fun σ' m' acc hR' _ _ ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨by omega, σ', hR',
      fun k hk => h3 k (by omega), h4, h5, h6⟩)
    σ4 m4 4 hR4 h4M ⟨by omega, h4C, fun k hk => absurd hk (by omega), fun A _ => by rw [hσ4]; rfl,
      fun x a b _ => h4v x a b, by rw [hσ4]; rfl, by rw [hσ4]; rfl, by rw [hσ4]; rfl, by rw [hσ4]; rfl⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def prepZero (n : ℕ) : Stmt :=
  let L := layout n
  L.forUpA pK vN (L.seta aMRK pK vZ) ;;
  L.movv vZB vHP ;; L.addv vHP vHP vN ;;
  L.forUpA pK vN (L.addv vXd vZB pK ;; L.seth vXd vZ) ;;
  L.setv vRHP 0

theorem runs_prepZero (n : ℕ) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hN : σ.v vN = n) :
    Runs (prepZero n) m (fun m' k => k ≤ 20 * n + 20 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      MarkRep n σ' ∅ ∧ σ'.v vZB = σ.v vHP ∧ σ'.v vHP = σ.v vHP + n ∧ σ'.v vRHP = 0 ∧
      (∀ v < n, σ'.h (σ.v vHP + v) = 0) ∧ (∀ i < σ.v vHP, σ'.h i = σ.h i) ∧
      (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧
      (∀ x, x ≠ pK → x ≠ vZB → x ≠ vHP → x ≠ vXd → x ≠ vRHP → σ'.v x = σ.v x) ∧
      σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh) := by
  have hL := layout_wf n
  unfold prepZero
  have l1 := runs_forUpA hL pK vN ((layout n).seta aMRK pK vZ)
    (fun j σ' acc => acc ≤ 1 + 5 * j ∧ (∀ v < j, σ'.a aMRK v = 0) ∧ (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧
      (∀ x, x ≠ pK → σ'.v x = σ.v x) ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    (fun m' acc => acc ≤ 5 * n + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧ (∀ v < n, σ'.a aMRK v = 0) ∧
      (∀ A, A ≠ aMRK → σ'.a A = σ.a A) ∧
      (∀ x, x ≠ pK → σ'.v x = σ.v x) ∧ σ'.h = σ.h ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    n (writable n pK (by decide) (by decide)) (nv_lt n vN (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, fun x hx => by
      simp [Function.update_of_ne hx, h4 x hx], h5⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine (runs_seta hL hR' (arr_lt n aMRK (by decide)) (nv_lt n pK (by decide))
        (nv_lt n vZ (by decide)) (by simp [hjv]; omega)).mono ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine ⟨_, hR1, by simp [hjv], by simp [hNv], by omega, ?_, ?_, fun x hx => by simp [h4 x hx],
        by simp [h5], by simp [h6], by simp [h7], by simp [h8]⟩
      · intro v hv
        simp only [AState.setA_a, Function.update_self]
        by_cases hvj : v = j
        · subst hvj; simp [hjv, h4 vZ (by decide), hZ]
        · rw [Function.update_of_ne (by rw [hjv]; exact hvj)]; exact h2 v (by omega)
      · intro A hA; simp [Function.update_of_ne hA, h3 A hA])
    (fun σ' m' acc hR' _ _ ⟨h1, h2⟩ => ⟨by omega, σ', hR', h2⟩)
    σ m 0 hR hN ⟨by omega, fun v hv => absurd hv (by omega), fun _ _ => rfl, fun _ _ => rfl,
      rfl, rfl, rfl, rfl⟩
  refine Runs.then l1 ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, h1M, h1a, h1v, h1h, h1r, h1ra, h1rh⟩
  have hZ1 : σ1.v vZ = 0 := by rw [h1v vZ (by decide), hZ]
  refine (runs_movv hR1 hZ1 (writable n vZB (by decide) (by decide)) (nv_lt n vHP (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_addv hL hR2 (writable n vHP (by decide) (by decide)) (nv_lt n vHP (by decide))
    (nv_lt n vN (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
  have h3ZB : σ3.v vZB = σ.v vHP := by rw [hσ3]; simp [Function.update_apply, h1v vHP (by decide)]
  have h3HP : σ3.v vHP = σ.v vHP + n := by
    rw [hσ3]; simp [Function.update_apply, h1v vHP (by decide), h1v vN (by decide), hN]
  have h3v : ∀ x, x ≠ pK → x ≠ vZB → x ≠ vHP → σ3.v x = σ.v x := fun x h1 h2 h3 => by
    rw [hσ3]; simp [Function.update_apply, h2, h3, h1v x h1]
  have l2 := runs_forUpA hL pK vN ((layout n).addv vXd vZB pK ;; (layout n).seth vXd vZ)
    (fun j σ' acc => acc ≤ 1 + 6 * j ∧ (∀ v < j, σ'.h (σ.v vHP + v) = 0) ∧
      (∀ i < σ.v vHP, σ'.h i = σ.h i) ∧ σ'.a = σ3.a ∧
      (∀ x, x ≠ pK → x ≠ vXd → σ'.v x = σ3.v x) ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    (fun m' acc => acc ≤ 6 * n + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧ (∀ v < n, σ'.h (σ.v vHP + v) = 0) ∧
      (∀ i < σ.v vHP, σ'.h i = σ.h i) ∧ σ'.a = σ3.a ∧
      (∀ x, x ≠ pK → x ≠ vXd → σ'.v x = σ3.v x) ∧ σ'.r = σ.r ∧ σ'.ra = σ.ra ∧ σ'.rh = σ.rh)
    n (writable n pK (by decide) (by decide)) (nv_lt n vN (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, fun x a b => by
      simp [Function.update_of_ne a, h5 x a b], h6⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      refine (runs_addv hL hR' (writable n vXd (by decide) (by decide)) (nv_lt n vZB (by decide))
        (nv_lt n pK (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1'⟩
      refine (runs_seth hL hR1' (nv_lt n vXd (by decide)) (nv_lt n vZ (by decide))).mono ?_
      rintro m2 _ ⟨rfl, hR2'⟩
      have eZB : σ'.v vZB = σ.v vHP := by rw [h5 vZB (by decide) (by decide), h3ZB]
      have eZ : σ'.v vZ = 0 := by rw [h5 vZ (by decide) (by decide), h3v vZ (by decide) (by decide)
        (by decide), hZ]
      refine ⟨_, hR2', by simp [Function.update_apply, hjv], by simp [Function.update_apply, hNv],
        by omega, ?_, ?_, by simp [h4], ?_, by simp [h6], by simp [h7], by simp [h8]⟩
      · intro v hv
        simp only [AState.setH_h, AState.setV_h, AState.setV_v, Function.update_self,
          Function.update_apply, show ¬ (vZ = vXd) from by decide, if_false, eZB, hjv, eZ]
        by_cases hvj : v = j
        · subst hvj; simp
        · rw [if_neg (by omega)]; exact h2 v (by omega)
      · intro i hi
        simp only [AState.setH_h, AState.setV_h, AState.setV_v, Function.update_self,
          Function.update_apply, show ¬ (vZ = vXd) from by decide, if_false, eZB, hjv]
        rw [if_neg (by omega)]
        exact h3 i hi
      · intro x a b; simp [Function.update_of_ne b, h5 x a b])
    (fun σ' m' acc hR' _ _ ⟨h1, h2⟩ => ⟨by omega, σ', hR', h2⟩)
    σ3 m3 0 hR3 (by rw [h3v vN (by decide) (by decide) (by decide), hN])
    ⟨by omega, fun v hv => absurd hv (by omega), fun i _ => by rw [hσ3]; exact congrFun h1h i, rfl,
      fun _ _ _ => rfl, by rw [hσ3]; exact h1r, by rw [hσ3]; exact h1ra, by rw [hσ3]; exact h1rh⟩
  refine Runs.then l2 ?_
  rintro m4 k4 ⟨hk4, σ4, hR4, h4z, h4h, h4a, h4v, h4r, h4ra, h4rh⟩
  refine (runs_setv hL hR4 (writable n vRHP (by decide) (by decide)) 0).mono ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine ⟨by omega, _, hR5, ?_, by simp [h4v vZB (by decide) (by decide), h3ZB],
    by simp [h4v vHP (by decide) (by decide), h3HP], by simp, h4z, h4h, ?_, ?_, h4r, h4ra, h4rh⟩
  · intro v
    simp only [AState.setV_a, h4a, Finset.notMem_empty, if_false]
    rw [hσ3]; exact h1M v.val v.isLt
  · intro A hA; simp only [AState.setV_a, h4a]; rw [hσ3]; exact h1a A hA
  · intro x a b c d e
    simp [Function.update_of_ne e, h4v x a d, h3v x a b c]

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def outStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.geta vXd aNTS vZ ;; L.geth vPB vXd ;;
  L.forUpA pK vN (L.addv vXd vPB pK ;; L.geth vAd vXd ;; L.seta aOUT pK vAd)

@[simp] theorem asize_OUT (n : ℕ) : (layout n).asize aOUT = n := by simp [layout, asize]

theorem runs_out (n : ℕ) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hN : σ.v vN = n) :
    Runs (outStmt n) m (fun m' k => k ≤ 8 * n + 10 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      (∀ v < n, σ'.a aOUT v = σ.h (σ.h (σ.a aNTS 0) + v))) := by
  have hL := layout_wf n
  unfold outStmt
  refine (runs_geta hL hR (writable n vXd (by decide) (by decide)) (arr_lt n aNTS (by decide))
    (nv_lt n vZ (by decide)) (by rw [hZ, asize_node n aNTS (by decide) (by decide)]; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_geth hL hR1 (writable n vPB (by decide) (by decide)) (nv_lt n vXd (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have h2P : σ2.v vPB = σ.h (σ.a aNTS 0) := by rw [hσ2]; simp [hZ]
  have h2h : σ2.h = σ.h := by rw [hσ2]; rfl
  have := runs_forUpA hL pK vN ((layout n).addv vXd vPB pK ;; (layout n).geth vAd vXd ;;
      (layout n).seta aOUT pK vAd)
    (fun j σ' acc => acc ≤ 5 + 8 * j ∧ (∀ v < j, σ'.a aOUT v = σ.h (σ.h (σ.a aNTS 0) + v)) ∧
      σ'.h = σ.h ∧ σ'.v vPB = σ.h (σ.a aNTS 0))
    (fun m' acc => acc ≤ 8 * n + 10 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      (∀ v < n, σ'.a aOUT v = σ.h (σ.h (σ.a aNTS 0) + v)))
    n (writable n pK (by decide) (by decide)) (nv_lt n vN (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by
      simp [Function.update_of_ne (show vPB ≠ pK by decide), h4]⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨h1, h2, h3, h4⟩
      refine (runs_addv hL hR' (writable n vXd (by decide) (by decide)) (nv_lt n vPB (by decide))
        (nv_lt n pK (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1'⟩
      refine (runs_geth hL hR1' (writable n vAd (by decide) (by decide)) (nv_lt n vXd (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2'⟩
      refine (runs_seta hL hR2' (arr_lt n aOUT (by decide)) (nv_lt n pK (by decide))
        (nv_lt n vAd (by decide)) (by simp [hjv]; omega)).mono ?_
      rintro m3 _ ⟨rfl, hR3'⟩
      refine ⟨_, hR3', by simp [Function.update_apply, hjv], by simp [Function.update_apply, hNv],
        by omega, ?_, by simp [h3], by simp [Function.update_apply, h4]⟩
      intro v hv
      simp only [AState.setA_a, Function.update_self, AState.setV_v, AState.setV_h]
      simp only [Function.update_apply, show ¬ (pK = vAd) from by decide,
        show ¬ (pK = vXd) from by decide, if_true, if_false, hjv, h3, h4]
      by_cases hvj : v = j
      · subst hvj; simp
      · rw [if_neg hvj]; exact h2 v (by omega))
    (fun σ' m' acc hR' _ _ ⟨h1, h2, _⟩ => ⟨by omega, σ', hR', h2⟩)
    σ2 m2 4 hR2 (by rw [hσ2]; simp [hN]) ⟨by omega, fun v hv => absurd hv (by omega), h2h, h2P⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/Main1.lean =====
section
/-! # Composition, part 1: initialization phases -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def phase1 (n : ℕ) : Stmt := wtCopy n ;; unpackStmt n ;; adjPhase n

/-- What the first phases establish. -/
structure P1Post (n w : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (σ : AState) : Prop where
  vN : σ.v vN = n
  vW : σ.v vW = w
  wt : ∀ i (h : i < n), σ.ra raWT i = weight ⟨i, h⟩
  rows : ∀ u < n, RowOK n edge σ u
  own : ∀ v < n, σ.a aOWN v = 0
  nsb0 : σ.a aNSB 0 = 0
  nsl0 : σ.a aNSL 0 = 0

theorem runs_phase1 (n w : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (σ : AState)
    (m : Mem) (hR : Rel (layout n) σ m) (hI : InitFacts n w edge weight σ) :
    Runs (phase1 n) m (fun m' k => k ≤ 60 * (n + 1) ^ 2 + 8 * n + 3100 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      P1Post n w edge weight σ') := by
  unfold phase1
  refine (runs_wtCopy n weight σ m hR hI.vN (fun x _ => hI.rv x) hI.win1).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, hF1, hW1⟩
  set b : ℕ → ℕ := fun t => tbl n edge (K0 - 2 + t)
  have hb : ∀ j, b j ≤ 1 := fun j => tbl_le_one n edge _
  have hPK : σ1.v vPK = bitsVal b 0 101 := by
    rw [hF1.v vPK (by decide) (by decide) (by decide) (by decide), hI.vPK, packVal_bits]
    congr 1; funext t
    simp only [b]
    rw [if_pos (by unfold K0; omega), show K0 + t - 2 = K0 - 2 + t by unfold K0; omega]
  refine (runs_unpack n b hb σ1 m1 hR1 hPK).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hF2, hP2⟩
  have hN2 : σ2.v vN = n := by
    rw [hF2.v vN (by simp [UVar]), hF1.v vN (by decide) (by decide) (by decide) (by decide), hI.vN]
  have ha21 : ∀ A, A ≠ aPOW → A ≠ aPATCH → σ2.a A = σ.a A := fun A h1 h2 => by
    rw [hF2.a A h1 h2, hF1.a]
  have hT2 : TblViews n edge σ2 :=
    ⟨fun j hj => by rw [ha21 aTIN1 (by decide) (by decide)]; exact hI.tin1 j hj,
     fun j hj => by rw [ha21 aTIN2 (by decide) (by decide)]; exact hI.tin2 j hj,
     fun t ht => hP2 t ht⟩
  refine (runs_adjPhase n edge σ2 m2 hR2 hN2 hT2).mono ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, hF3, hrows⟩
  have ha3 : ∀ A, ¬ PArr A → A ≠ aPOW → A ≠ aPATCH → σ3.a A = σ.a A := fun A h1 h2 h3 => by
    rw [hF3.a A h1, ha21 A h2 h3]
  refine ⟨by omega, σ3, hR3,
    { vN := by rw [hF3.v vN (by simp [PVar, NVar]), hN2]
      vW := by rw [hF3.v vW (by simp [PVar, NVar]), hF2.v vW (by simp [UVar]),
        hF1.v vW (by decide) (by decide) (by decide) (by decide), hI.vW]
      wt := fun i h => by rw [hF3.ra, hF2.ra]; exact hW1 i h
      rows := hrows
      own := fun v hv => by
        rw [ha3 aOWN (by simp [PArr]) (by decide) (by decide)]
        exact hI.high aOWN (by decide) (by decide) v (by simp [asize, hsize, NA, aOWN]; omega)
      nsb0 := by
        rw [ha3 aNSB (by simp [PArr]) (by decide) (by decide)]
        exact hI.high aNSB (by decide) (by decide) 0 (by simp [asize, hsize, NA, aNSB])
      nsl0 := by
        rw [ha3 aNSL (by simp [PArr]) (by decide) (by decide)]
        exact hI.high aNSL (by decide) (by decide) 0 (by simp [asize, hsize, NA, aNSL]) }⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/Main2.lean =====
section
/-! # Composition, part 2: tree, DP, output -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def phase2 (n : ℕ) (split : Stmt) : Stmt :=
  treePhase n split ;; prepPow n ;; prepZero n ;; dpDriver n ;; outStmt n

/-- The optimality statement for the output array. -/
def OutOK (n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) (σ : AState) : Prop :=
  (∀ v < n, σ.a aOUT v ≤ 1) ∧
  (theG n edge).IsIndepSet ((Finset.univ.filter (fun v : Fin n => σ.a aOUT v.val = 1) : Finset (Fin n)) :
    Set (Fin n)) ∧
  ∀ S : Finset (Fin n), (theG n edge).IsIndepSet (S : Set (Fin n)) →
    ∑ i ∈ S, weight i ≤ ∑ i ∈ Finset.univ.filter (fun v : Fin n => σ.a aOUT v.val = 1), weight i

def phase2Cost (n β wx : ℕ) (cb : ℕ → ℕ) : ℕ :=
  4 + (2 * n + 2) * (10 * n + 22 + cb β) + 30 * n + 50 + 2 + (2 * n + 1) * (nodeCost n β wx + 2) +
    8 * n + 10

theorem treeDone_of_inv {n : ℕ} {edge : Fin n → Fin n → Bool} {Bnd : Prop} {β wx : ℕ}
    {σ0 σ : AState} {Wg : ℕ → Finset (Fin n)} (hT : TreeInv n edge Bnd β wx σ0 σ Wg)
    (hNI : σ.v vNI = σ.v vNC) : TreeDone edge Bnd β wx σ Wg :=
  ⟨by have := hT.bound; omega, fun j hj => hT.done j (by rw [hNI]; exact hj), hT.node, hT.sizes⟩

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

/-- The root entry yields an optimal output. -/
theorem out_of_root (σt σ : AState) (Wg : ℕ → Finset (Fin n)) (hroot : Wg 0 = Finset.univ)
    (hS0 : Slist σt 0 = []) (h0 : 0 < σt.v vNC)
    (hD : DInv edge weight σt Wg σ 0) (σ' : AState)
    (hout : ∀ v < n, σ'.a aOUT v = σ.h (σ.h (σ.a aNTS 0) + v)) : OutOK n edge weight σ' := by
  have htab := hD.tab 0 le_rfl h0 0 (by rw [hS0]; simp)
  obtain ⟨hE, hBM, -, -, -⟩ := htab
  rw [hroot, hS0, Nat.add_zero, Nat.add_zero] at hE
  rw [Nat.add_zero] at hBM
  have hdec : decodeSet n [] 0 = ∅ := by ext v; simp [decodeSet]
  rw [hdec] at hE
  set p := σ.h (σ.a aNTS 0)
  have hset : Finset.univ.filter (fun v : Fin n => σ'.a aOUT v.val = 1) = bmSetH n σ.h p := by
    ext v; simp only [bmSetH, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hout v.val v.isLt]
  obtain ⟨⟨-, hind, -⟩, hval, hopt⟩ := hE
  refine ⟨fun v hv => by rw [hout v hv]; exact hBM v hv, by rw [hset]; exact hind, ?_⟩
  intro S hS
  rw [hset, ← hval]
  exact hopt S ⟨Finset.subset_univ _, hS, by simp⟩

end Solver
end WSL

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

variable {n : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)

set_option maxHeartbeats 1000000 in
theorem runs_phase2 {w : ℕ} {PF : AState → Prop} {Bnd : Prop} {β wx : ℕ} {split : Stmt}
    {cb : ℕ → ℕ} (hS : SplitSpec n edge PF Bnd β wx split cb) (hPF : PFStable PF)
    (hcb : Monotone cb) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hP : P1Post n w edge weight σ) (hPF0 : PF (treeInit σ)) :
    Runs (phase2 n split) m (fun m' k => (Bnd → k ≤ phase2Cost n β wx cb) ∧
      ∃ σ', Rel (layout n) σ' m' ∧ OutOK n edge weight σ') := by
  unfold phase2
  refine (runs_treePhase n edge hS hPF hcb σ m hR hP.own hP.nsb0 hP.nsl0 hP.vN hPF0).then ?_
  rintro m1 k1 ⟨hk1, σt, Wg, hR1, hT, hNI⟩
  have hTD := treeDone_of_inv hT hNI
  have hZt : σt.v vZ = 0 := hT.z
  have hNt : σt.v vN = n := by
    rw [hT.tp vN (by simp [TPVar]) (by decide)]; simp [treeInit, hP.vN]
  refine (runs_prepPow n σt m1 hR1 hZt hNt).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, h2pow, h2a, h2v, h2h, h2r, h2ra, h2rh⟩
  refine (runs_prepZero n σ2 m2 hR2 (by rw [h2v vZ (by decide) (by decide) (by decide), hZt])
    (by rw [h2v vN (by decide) (by decide) (by decide), hNt])).then ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, h3M, h3ZB, h3HP, h3RHP, h3z, h3h, h3a, h3v, h3r, h3ra, h3rh⟩
  have e3 : ∀ x, x ≠ pCUR → x ≠ pM → x ≠ pK → x ≠ vZB → x ≠ vHP → x ≠ vXd → x ≠ vRHP →
      σ3.v x = σt.v x := fun x a b c d e f g => by rw [h3v x c d e f g, h2v x a b c]
  have hprot : ∀ A, TProt A → σt.a A = σ.a A := hT.prot
  have hadj : ∀ A, A ≠ aPOW2 → A ≠ aMRK → σ3.a A = σt.a A := fun A h1 h2 => by
    rw [h3a A h2, h2a A h1]
  have hC3 : DPCtx n edge weight σ3 :=
    { N := by rw [e3 vN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hNt]
      Z := by rw [e3 vZ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), hZt]
      pow := by rw [h3a aPOW2 (by decide)]; exact h2pow
      adj := fun u hu v hv => by
        rw [hadj aADJ (by decide) (by decide), hprot aADJ (by simp [TProt])]
        exact (hP.rows u hu).adj v hv
      row := fun u hu => by
        rw [hadj aROW (by decide) (by decide), hprot aROW (by simp [TProt])]
        exact (hP.rows u hu).row
      wt := fun i h => by rw [h3ra, h2ra, hT.ra]; exact hP.wt i h }
  have hFr : Frozen σt σ3 :=
    ⟨hadj aNSB (by decide) (by decide), hadj aNSL (by decide) (by decide),
     hadj aNXB (by decide) (by decide), hadj aNXL (by decide) (by decide),
     hadj aNCA (by decide) (by decide), hadj aNCB (by decide) (by decide),
     fun i hi => by rw [h3h i (by rw [h2v vHP (by decide) (by decide) (by decide)]; exact hi), h2h],
     e3 vNC (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     by rw [h3HP, h2v vHP (by decide) (by decide) (by decide)]; omega⟩
  refine (runs_dpDriver edge weight σt Wg hTD σ3 m3 hR3 hC3 h3M hFr
    (by rw [h3ZB, h3HP]) (fun v hv => by rw [h3ZB]; exact h3z v hv)).then ?_
  rintro m4 k4 ⟨hk4, σ4, hR4, hD4⟩
  refine (runs_out n σ4 m4 hR4 hD4.ctx.Z hD4.ctx.N).mono ?_
  rintro m5 k5 ⟨hk5, σ5, hR5, hout⟩
  have hroot := hT.root
  have hS0 : Slist σt 0 = [] := by simp [Slist, heapList, hroot.2]
  have h0 : 0 < σt.v vNC := hT.nc_pos
  refine ⟨fun hB => ?_, σ5, hR5, out_of_root edge weight σt σ4 Wg hroot.1 hS0 h0 hD4 σ5 hout⟩
  have := hk1 hB
  have := hk4 hB
  unfold phase2Cost
  generalize (2 * n + 2) * (10 * n + 22 + cb β) = A at *
  generalize (2 * n + 1) * (nodeCost n β wx + 2) = B at *
  omega

end Solver
end WSL
end

-- ===== from Solutions/WS/Main3.lean =====
section
/-! # Composition, part 3: the whole program -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

def mainStmt (n : ℕ) (split : Stmt) : Stmt := setupStmt ;; phase1 n ;; phase2 n split

def mainCost (n β wx : ℕ) (cb : ℕ → ℕ) : ℕ :=
  4 * n + 269 + (60 * (n + 1) ^ 2 + 8 * n + 3100) + phase2Cost n β wx cb

theorem runs_main {n w : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    {PF : AState → Prop} {Bnd : Prop} {β wx : ℕ} {split : Stmt}
    {cb : ℕ → ℕ} (hS : SplitSpec n edge PF Bnd β wx split cb) (hPF : PFStable PF)
    (hcb : Monotone cb) (hPF0 : ∀ σ, P1Post n w edge weight σ → PF (treeInit σ)) :
    Runs (mainStmt n split) ⟨(planarRAMInput n w edge weight).natMem,
        (planarRAMInput n w edge weight).realMem⟩
      (fun m' k => (Bnd → k ≤ mainCost n β wx cb) ∧
        ∃ σ', Rel (layout n) σ' m' ∧ OutOK n edge weight σ') := by
  unfold mainStmt
  refine (runs_setup _ n w (by simp [planarRAMInput]) (by simp [planarRAMInput])).then ?_
  rintro M k0 ⟨hk0, hSP⟩
  have hR0 := rel_init n w _ _ M hSP
  have hI := init_facts n w edge weight M hSP
  refine (runs_phase1 n w edge weight _ M hR0 hI).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, hP1⟩
  refine (runs_phase2 edge weight hS hPF hcb σ1 m1 hR1 hP1 (hPF0 σ1 hP1)).mono ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hO⟩
  refine ⟨fun hB => ?_, σ2, hR2, hO⟩
  have := hk2 hB
  unfold mainCost
  omega

/-- Reading the output region of memory. -/
theorem out_mem {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (v : ℕ) (hv : v < n) :
    m.nat (2 + n * n + v) = σ.a aOUT v := by
  have := hR.arrs aOUT (by simp [layout, NA, aOUT]) v (by simp [layout, asize, hv])
  simpa [layout, abase, nn] using this

theorem main_result {n w : ℕ} (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ)
    {PF : AState → Prop} {Bnd : Prop} {β wx : ℕ} {split : Stmt}
    {cb : ℕ → ℕ} (hS : SplitSpec n edge PF Bnd β wx split cb) (hPF : PFStable PF)
    (hcb : Monotone cb) (hPF0 : ∀ σ, P1Post n w edge weight σ → PF (treeInit σ)) :
    ∃ t : ℕ, (Bnd → t ≤ mainCost n β wx cb) ∧
      let result := planarRAMRun (mkProgram (mainStmt n split)) (planarRAMInput n w edge weight) t
      (mkProgram (mainStmt n split))[result.pc]? = some PlanarRAMInstruction.halt ∧
      (∀ i : Fin n, result.natMem (2 + n * n + i.val) ≤ 1) ∧
      (theG n edge).IsIndepSet (planarRAMOutput n result : Set (Fin n)) ∧
      ∀ S : Finset (Fin n), (theG n edge).IsIndepSet (S : Set (Fin n)) →
        ∑ i ∈ S, weight i ≤ ∑ i ∈ planarRAMOutput n result, weight i := by
  obtain ⟨m', k, hE, hk, σ', hR, hO⟩ := runs_main edge weight hS hPF hcb hPF0 (w := w)
  have hrun := mkProgram_run hE
  have hin : planarRAMInput n w edge weight =
      toState 0 ⟨(planarRAMInput n w edge weight).natMem, (planarRAMInput n w edge weight).realMem⟩ :=
    rfl
  refine ⟨k, hk, ?_⟩
  simp only
  rw [hin, hrun]
  have hset : planarRAMOutput n (toState (mainStmt n split).size m') =
      Finset.univ.filter (fun v : Fin n => σ'.a aOUT v.val = 1) := by
    ext v
    unfold planarRAMOutput toState
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rw [out_mem σ' m' hR v.val v.isLt]
  refine ⟨mkProgram_halt _, fun i => ?_, ?_, ?_⟩
  · simp only [toState]; rw [out_mem σ' m' hR i.val i.isLt]; exact hO.1 i.val i.isLt
  · rw [hset]; exact hO.2.1
  · rw [hset]; exact hO.2.2

end Solver
end WSL
end

-- ===== from Solutions/WS/Final1.lean =====
section
/-! # Final assembly, part 1: side conditions and the edge bound -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem pfStable (n : ℕ) (edge : Fin n → Fin n → Bool) (w : ℕ) : PFStable (PFw n edge w) := by
  intro σ σ' hP ha hv _
  refine ⟨hP.1.congr (ha _ (Or.inr (Or.inl rfl))) (ha _ (Or.inr (Or.inr (Or.inl rfl))))
    (ha _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (ha _ (Or.inl rfl)), ?_⟩
  rw [hv vW (Or.inr (Or.inl rfl)) (by decide), hP.2]

theorem splitCb_mono (n : ℕ) (edge : Fin n → Fin n → Bool) (w : ℕ) : Monotone (splitCb n edge w) := by
  intro a b hab
  have h2 : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  unfold splitCb preCost partCost tryCost buildCost
  have h3 : 60 * a + 50 + flowCost n edge (w + 1) + 5 ≤ 60 * b + 50 + flowCost n edge (w + 1) + 5 := by omega
  have h4 := Nat.mul_le_mul h2 h3
  have h5 := Nat.mul_le_mul h2 (Nat.add_le_add_right h4 5)
  omega

theorem pf0 (n w : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ) :
    ∀ σ, P1Post n w edge weight σ → PFw n edge w (treeInit σ) := by
  intro σ hP
  refine ⟨RowsOK.congr (fun u hu => hP.rows u hu) rfl rfl rfl rfl, ?_⟩
  simp only [treeInit, AState.setV]
  rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide),
    Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
  exact hP.vW

theorem dsum_le {n : ℕ} (edge : Fin n → Fin n → Bool) (w : ℕ)
    (h : RobertsonSeymour1986.GM5.TreewidthLE (theG n edge) w) : Dsum n edge ≤ 2 * w * n := by
  classical
  have hb := TW.edge_bound (theG n edge) w h
  rw [Fintype.card_fin] at hb
  refine le_trans (le_of_eq ?_) hb
  unfold Dsum
  rw [Finset.sum_range (fun v => (nbrs n edge v).length)]
  apply Finset.sum_congr rfl
  intro v _
  unfold nbrs nbrsUpTo
  rw [length_filter_range n (fun x => adjN n edge v.val x), ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, (theG_adj n edge v ⟨x, hx⟩).mpr h, rfl⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.isLt, (theG_adj n edge v y).mp hy⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/Final2.lean =====
section
/-! # Final assembly, part 2: the explicit running-time bound -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem time_bound (n : ℕ) (edge : Fin n → Fin n → Bool) (w : ℕ)
    (hB : RobertsonSeymour1986.GM5.TreewidthLE (theG n edge) w) :
    mainCost n (3 * w + 6) (w + 2) (splitCb n edge w) + 1 ≤ 10 ^ 8 * 2 ^ (8 * w) * (n + 1) ^ 2 := by
  have hwP : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have hD0 := dsum_le edge w hB
  generalize hPdef : 2 ^ w = P at hwP
  have h8 : 2 ^ (8 * w) = P ^ 8 := by rw [pow_mul', hPdef]
  have h2β : 2 ^ (3 * w + 6) = 64 * P ^ 3 := by rw [pow_add, pow_mul', hPdef]; ring
  have h2x : 2 ^ (w + 2) = 4 * P := by rw [pow_add, hPdef]; ring
  rw [h8]
  generalize hN : n + 1 = N
  have hP1 : 1 ≤ P := by omega
  have hN1 : 1 ≤ N := by omega
  have hmono : ∀ a b : ℕ, a ≤ b → P ^ a ≤ P ^ b * N := fun a b hab =>
    le_trans (Nat.pow_le_pow_right hP1 hab) (Nat.le_mul_of_pos_right _ hN1)
  have m01 := hmono 0 1 (by norm_num)
  have m02 := hmono 0 2 (by norm_num)
  have m12 := hmono 1 2 (by norm_num)
  have m03 := hmono 0 3 (by norm_num)
  have m13 := hmono 1 3 (by norm_num)
  have m23 := hmono 2 3 (by norm_num)
  have m08 := hmono 0 8 (by norm_num)
  have m18 := hmono 1 8 (by norm_num)
  have m38 := hmono 3 8 (by norm_num)
  have m68 := hmono 6 8 (by norm_num)
  have mN : P ^ 8 * N ≤ P ^ 8 * N ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hN1)
  have m8 : P ^ 8 * 1 ≤ P ^ 8 * N := Nat.mul_le_mul_left _ hN1
  simp only [pow_zero, pow_one] at m01 m02 m03 m08
  have nN : ∀ k : ℕ, N ≤ P ^ k * N := fun k => Nat.le_mul_of_pos_left _ (Nat.pow_pos (n := k) hP1)
  have n1 := nN 1
  have n2 := nN 2
  have n3 := nN 3
  have n8 := nN 8
  simp only [pow_one] at n1
  -- edges
  have hD : Dsum n edge ≤ 2 * (P * N) := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (show w ≤ P by omega)) (show n ≤ N by omega)
    linarith
  have hR : roundCost n edge + 2 ≤ 432 * (P * N) := by
    unfold roundCost bfsCost; linarith
  have hF : flowCost n edge (w + 1) ≤ 1316 * (P ^ 2 * N) := by
    unfold flowCost
    have := Nat.mul_le_mul (show w + 1 + 2 ≤ 3 * P by omega) hR
    linarith
  have hT : tryCost n edge (3 * w + 6) (w + 1) + 5 ≤ 1731 * (P ^ 2 * N) := by
    unfold tryCost; linarith
  have hPart : partCost n edge (3 * w + 6) (w + 1) ≤ 7090498 * (P ^ 8 * N) := by
    unfold partCost; rw [h2β]
    have h1 := Nat.mul_le_mul_left (64 * P ^ 3) hT
    have h1' : 64 * P ^ 3 * (tryCost n edge (3 * w + 6) (w + 1) + 5) + 5 ≤
        110789 * (P ^ 5 * N) := by
      have : 64 * P ^ 3 * (1731 * (P ^ 2 * N)) = 110784 * (P ^ 5 * N) := by ring
      have m05 := hmono 0 5 (by norm_num); simp only [pow_zero] at m05
      omega
    have h2 := Nat.mul_le_mul_left (64 * P ^ 3) h1'
    have : 64 * P ^ 3 * (110789 * (P ^ 5 * N)) = 7090496 * (P ^ 8 * N) := by ring
    omega
  have hCb : 10 * n + 22 + splitCb n edge w (3 * w + 6) ≤ 7092000 * (P ^ 8 * N) := by
    unfold splitCb preCost buildCost; linarith
  -- node cost
  have hTbc : tbc n (3 * w + 6) (w + 2) (3 * w + 6) (3 * w + 6) + 13 ≤ 3942 * (P ^ 3 * N) := by
    unfold tbc; rw [h2x]
    have a1 := Nat.mul_le_mul (show w + 2 ≤ 2 * P by omega)
      (show 16 * (3 * w + 6 + (w + 2)) + 20 ≤ 148 * P by omega)
    have a2 : (w + 2) * (16 * (3 * w + 6 + (w + 2)) + 20) + 14 * (3 * w + 6 + (3 * w + 6)) +
        50 * (w + 2) + 83 ≤ 781 * P ^ 2 := by
      have pp : P ^ 1 ≤ P ^ 2 := Nat.pow_le_pow_right hP1 (by norm_num)
      have p1 : 1 ≤ P ^ 2 := Nat.one_le_pow _ _ hP1
      simp only [pow_one] at pp
      linarith
    have a3 := Nat.mul_le_mul_left (4 * P) a2
    have : 4 * P * (781 * P ^ 2) = 3124 * P ^ 3 := by ring
    have m33 : P ^ 3 * 1 ≤ P ^ 3 * N := Nat.mul_le_mul_left _ hN1
    linarith
  have hNode : nodeCost n (3 * w + 6) (w + 2) + 2 ≤ 252340 * (P ^ 8 * N) := by
    unfold nodeCost; rw [h2β]
    have a1 := Nat.mul_le_mul_left (64 * P ^ 3) hTbc
    have : 64 * P ^ 3 * (3942 * (P ^ 3 * N)) = 252288 * (P ^ 6 * N) := by ring
    have k68 : P ^ 6 * N ≤ P ^ 8 * N :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hP1 (by norm_num))
    omega
  -- main
  unfold mainCost phase2Cost
  have e1 : 2 * n + 2 = 2 * N := by omega
  have b1 := Nat.mul_le_mul (le_of_eq e1) hCb
  have b2 := Nat.mul_le_mul (show 2 * n + 1 ≤ 2 * N by omega) hNode
  have c1 : 2 * N * (7092000 * (P ^ 8 * N)) = 14184000 * (P ^ 8 * N ^ 2) := by ring
  have c2 : 2 * N * (252340 * (P ^ 8 * N)) = 504680 * (P ^ 8 * N ^ 2) := by ring
  have c3 : (n + 1) ^ 2 ≤ P ^ 8 * N ^ 2 := by
    rw [hN]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (n := 8) hP1)
  have c4 : 10 ^ 8 * P ^ 8 * N ^ 2 = 10 ^ 8 * (P ^ 8 * N ^ 2) := by ring
  rw [c4]
  omega

end Solver
end WSL
end

-- ===== from Solutions/WS/Final3.lean =====
section
set_option autoImplicit false
open scoped BigOperators
open WilliamsonShmoys

namespace WSL
namespace Solver

theorem mainStmt_indep (n : ℕ) : mainStmt n (splitStmt n) = mainStmt 0 (splitStmt 0) := rfl

theorem final :
    ∃ (program : List PlanarRAMInstruction) (C d : ℕ),
      0 < C ∧ 0 < d ∧
      ∀ (w n : ℕ) (edge : Fin n → Fin n → Bool) (weight : Fin n → ℝ),
        let G := SimpleGraph.fromRel (fun u v => edge u v = true)
        RobertsonSeymour1986.GM5.TreewidthLE G w →
        ∃ t : ℕ, t + 1 ≤ C * 2 ^ (d * w) * (n + 1) ^ 2 ∧
          let result := planarRAMRun program (planarRAMInput n w edge weight) t
          program[result.pc]? = some PlanarRAMInstruction.halt ∧
          (∀ i : Fin n, result.natMem (2 + n * n + i.val) ≤ 1) ∧
          G.IsIndepSet (planarRAMOutput n result : Set (Fin n)) ∧
          ∀ S : Finset (Fin n), G.IsIndepSet (S : Set (Fin n)) →
            ∑ i ∈ S, weight i ≤ ∑ i ∈ planarRAMOutput n result, weight i := by
  refine ⟨mkProgram (mainStmt 0 (splitStmt 0)), 10 ^ 8, 8, by norm_num, by norm_num, ?_⟩
  intro w n edge weight G hB
  obtain ⟨t, ht, hres⟩ := main_result (w := w) edge weight (splitSpec n edge w) (pfStable n edge w)
    (splitCb_mono n edge w) (pf0 n w edge weight)
  rw [mainStmt_indep] at hres
  exact ⟨t, le_trans (Nat.succ_le_succ (ht hB)) (time_bound n edge w hB), hres⟩

end Solver
end WSL
end


