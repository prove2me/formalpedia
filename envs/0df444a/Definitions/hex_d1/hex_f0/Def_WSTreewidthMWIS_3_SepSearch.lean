-- Prove2me | Definitions.hex_d1.hex_f0.Def_WSTreewidthMWIS_3_SepSearch
-- name    : WSTreewidthMWIS_3_SepSearch
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:52:21.299776+00:00
-- url     : https://prove2.me/theorems/d1f0269a-9b10-517b-aac9-29a8810ef88e
-- title:
--   Breadth-first search, augmenting flows and the separator search on the RAM
-- statement:
--   Library module (part 3 of 5) supporting `WilliamsonShmoys.treewidth_mwis_ram_solver`.
--
--   It contains RAM implementations of breadth-first search in a residual network, augmentation, and the max-flow loop that is capped at $w+2$ rounds. Each comes with a correctness proof and an explicit step bound. It also contains the exhaustive search over pairs of subsets $A,B$ of the current bag $W$ for a small vertex separator, with $|W|\le 3w+6$ (a search over $2^{|W|}\cdot 2^{|W|}$ pairs).
--
--   **Formalization Note.** Sorry-free definitions and lemmas, building on `VertexFlow_UnitCapacity`. Namespace `WSL`.
-- source:
--   Williamson & Shmoys, The Design of Approximation Algorithms (Cambridge Univ. Press, 2011), Section 10.2 (Baker's technique; dynamic programming over tree decompositions of bounded treewidth), and Robertson & Seymour, Graph Minors II (J. Algorithms 7, 1986) for balanced separators of graphs of bounded tree-width.

import Definitions.hex_58.hex_6d.Def_WSTreewidthMWIS_2_TreeDP
import Definitions.hex_47.hex_f8.Def_VertexFlow_UnitCapacity

-- ===== from Solutions/WS/SpDefs.lean =====
section
/-! # The separator split: identifiers, the flow network read from memory, array clearing -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

abbrev aLAB : ℕ := 22
abbrev aFV : ℕ := 23
abbrev aPRD : ℕ := 24
abbrev aSUC : ℕ := 25
abbrev aVS : ℕ := 26
abbrev aPAR : ℕ := 27
abbrev aQ : ℕ := 28

abbrev sI : ℕ := 48
abbrev sQH : ℕ := 49
abbrev sQT : ℕ := 50
abbrev sX : ℕ := 51
abbrev sV : ℕ := 52
abbrev sY : ℕ := 53
abbrev sP : ℕ := 54
abbrev sRCH : ℕ := 55
abbrev sE : ℕ := 56
abbrev sJ : ℕ := 57
abbrev sD : ℕ := 58
abbrev sU : ℕ := 59
abbrev sT : ℕ := 61
abbrev sC : ℕ := 62
abbrev sR : ℕ := 63
abbrev sST : ℕ := 64
abbrev sCNT : ℕ := 65
abbrev sA : ℕ := 66
abbrev sB : ℕ := 67
abbrev sK : ℕ := 68
abbrev sRA : ℕ := 69
abbrev sRB : ℕ := 70
abbrev sPW : ℕ := 71
abbrev sNA : ℕ := 72
abbrev sNB : ℕ := 73
abbrev sNX : ℕ := 74
abbrev sCF : ℕ := 75
abbrev sFND : ℕ := 76
abbrev sS : ℕ := 77
abbrev sSB : ℕ := 78
abbrev sW1 : ℕ := 86
abbrev sM : ℕ := 87
abbrev sN2 : ℕ := 88
abbrev sT2 : ℕ := 89
abbrev sT3 : ℕ := 90
abbrev sI2 : ℕ := 91
abbrev sOW : ℕ := 92

@[simp] theorem asize_hi (n A : ℕ) (h1 : 22 ≤ A) (h2 : A < 40) : (layout n).asize A = 2 * n + 2 := by
  simp only [layout, asize]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by unfold NA; omega)]
  unfold hsize
  rw [if_neg (by unfold aPATCH aPOW; omega), if_neg (by unfold aADJ aNB; omega), if_pos (Or.inr h1)]

@[simp] theorem na_layout (n : ℕ) : (layout n).na = 40 := rfl

/-- The flow state stored in memory. -/
def FS (σ : AState) : Flow.FState := ⟨σ.a aFV, σ.a aPRD, σ.a aSUC⟩

/-- The flow network of the current partition attempt at node `i`. -/
def netOf (n : ℕ) (edge : Fin n → Fin n → Bool) (σ : AState) (i : ℕ) : Flow.Net where
  inH v := v < n ∧ (σ.a aOWN v = i ∨ σ.a aLAB v = 1 ∨ σ.a aLAB v = 2)
  adj u v := adjN n edge u v
  pa v := σ.a aLAB v = 1
  pb v := σ.a aLAB v = 2

/-- Decoding a split node: `x < n` is the in-copy of `x`, `n + v` the out-copy of `v`. -/
def dec (n x : ℕ) : ℕ × Bool := if x < n then (x, false) else (x - n, true)

/-- Clear `A[0..N)`. -/
def clrStmt (n A N : ℕ) : Stmt := (layout n).forUpA sI N ((layout n).seta A sI vZ)

theorem runs_clr (n A N : ℕ) (hA : A < NA) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hZ : σ.v vZ = 0) (hN : N < 101) (hNI : N ≠ sI) (hb : σ.v N ≤ (layout n).asize A) :
    Runs (clrStmt n A N) m (fun m' k => k ≤ 5 * σ.v N + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame (fun x => x = sI) (fun B => B = A) σ σ' ∧
      ∀ j, σ'.a A j = if j < σ.v N then 0 else σ.a A j) := by
  have hL := layout_wf n
  set k := σ.v N
  refine runs_forUpA hL sI N _ (fun j σ' acc => acc ≤ 5 * j + 1 ∧
      Frame (fun x => x = sI) (fun B => B = A) σ σ' ∧
      ∀ t, σ'.a A t = if t < j then 0 else σ.a A t)
    (fun m' k' => k' ≤ 5 * k + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame (fun x => x = sI) (fun B => B = A) σ σ' ∧
      ∀ j, σ'.a A j = if j < k then 0 else σ.a A j) k
    (writable n sI (by decide) (by decide)) (nv_lt n N hN) (Ne.symm hNI)
    (fun j σ' acc c ⟨h1, h2, h3⟩ => ⟨h1, h2.setV sI c rfl, by simpa using h3⟩) ?_ ?_ σ m 0 hR rfl
    ⟨le_refl _, Frame.refl σ, fun t => by simp⟩ |>.mono (fun m' k' h => by simpa using h)
  · rintro j σ' m' acc hj hR' hij hNk ⟨h1, h2, h3⟩
    refine (runs_seta hL hR' (show A < (layout n).na by simpa [layout] using hA)
      (nv_lt n sI (by decide)) (nv_lt n vZ (by decide)) (by rw [hij]; omega)).mono ?_
    rintro m'' _ ⟨rfl, hR''⟩
    refine ⟨_, hR'', by simp [hij], by simp only [AState.setA]; exact hNk, ?_⟩
    · refine ⟨by omega, h2.setA A _ _ rfl, fun t => ?_⟩
      simp only [AState.setA, Function.update_self, Function.update_apply, hij]
      rw [h2.v vZ (by decide), hZ]
      by_cases ht : t = j
      · subst ht; simp
      · rw [if_neg ht, h3 t]; split_ifs <;> first | rfl | omega
  · rintro σ' m' acc hR' _ _ ⟨h1, h2, h3⟩
    exact ⟨by omega, σ', hR', h2, h3⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS1.lean =====
section
/-! # Breadth-first search in the residual split graph: code and the push step -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

/-- Visit split node `sY` with parent `sX` (if not yet visited). -/
def pushStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.geta sT aVS sY ;;
  .ite (L.cLe sT vZ)
    (L.seta aVS sY vONE ;; L.addv sP sX vONE ;; L.seta aPAR sY sP ;; L.seta aQ sQT sY ;; L.incv sQT)
    .skip

def PushVar (x : ℕ) : Prop := x = sT ∨ x = sP ∨ x = sQT
def BArr (A : ℕ) : Prop := A = aVS ∨ A = aPAR ∨ A = aQ

theorem runs_push (n : ℕ) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hy : σ.v sY < 2 * n) (hq : σ.a aVS (σ.v sY) = 0 → σ.v sQT < 2 * n)
    (h01 : σ.a aVS (σ.v sY) ≤ 1) :
    Runs (pushStmt n) m (fun m' k => k ≤ 14 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame PushVar BArr σ σ' ∧
      (σ.a aVS (σ.v sY) = 1 → (∀ A, σ'.a A = σ.a A) ∧ σ'.v sQT = σ.v sQT) ∧
      (σ.a aVS (σ.v sY) = 0 →
        σ'.a aVS = Function.update (σ.a aVS) (σ.v sY) 1 ∧
        σ'.a aPAR = Function.update (σ.a aPAR) (σ.v sY) (σ.v sX + 1) ∧
        σ'.a aQ = Function.update (σ.a aQ) (σ.v sQT) (σ.v sY) ∧
        σ'.v sQT = σ.v sQT + 1)) := by
  have hL := layout_wf n
  set L := layout n
  unfold pushStmt
  refine (runs_geta hL hR (writable n sT (by decide) (by decide)) (show aVS < (layout n).na by rw [na_layout]; decide)
    (nv_lt n sY (by decide)) (by rw [asize_hi n aVS (by decide) (by decide)]; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have e1 : ∀ x, x ≠ sT → σ1.v x = σ.v x := fun x hx => by
    rw [hσ1]; simp [Function.update_of_ne hx]
  have e1T : σ1.v sT = σ.a aVS (σ.v sY) := by rw [hσ1]; simp
  have e1a : σ1.a = σ.a := by rw [hσ1]; rfl
  have hF1 : Frame PushVar BArr σ σ1 := by rw [hσ1]; exact Frame.of_setV _ _ (Or.inl rfl)
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cLe_eval hL hR1 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), e1T,
      e1 vZ (by decide), hZ] at hc
    have hv0 : σ.a aVS (σ.v sY) = 0 := by omega
    have hqt := hq hv0
    refine (runs_seta hL hR1 (show aVS < (layout n).na by rw [na_layout]; decide) (nv_lt n sY (by decide))
      (nv_lt n vONE (by decide)) (by rw [e1 sY (by decide), asize_hi n aVS (by decide) (by decide)]; omega)).then ?_
    rintro m2 _ ⟨rfl, hR2⟩
    obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
    refine (runs_addv hL hR2 (writable n sP (by decide) (by decide)) (nv_lt n sX (by decide))
      (nv_lt n vONE (by decide))).then ?_
    rintro m3 _ ⟨rfl, hR3⟩
    obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
    refine (runs_seta hL hR3 (show aPAR < (layout n).na by rw [na_layout]; decide) (nv_lt n sY (by decide))
      (nv_lt n sP (by decide)) (by rw [hσ3, hσ2, asize_hi n aPAR (by decide) (by decide)]; simp [e1 sY (by decide)]; omega)).then ?_
    rintro m4 _ ⟨rfl, hR4⟩
    obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
    refine (runs_seta hL hR4 (show aQ < (layout n).na by rw [na_layout]; decide) (nv_lt n sQT (by decide))
      (nv_lt n sY (by decide)) (by rw [hσ4, hσ3, hσ2, asize_hi n aQ (by decide) (by decide)]; simp [e1 sQT (by decide)]; omega)).then ?_
    rintro m5 _ ⟨rfl, hR5⟩
    obtain ⟨σ5, hσ5, hR5⟩ := hR5.gen
    refine (runs_incv hL hR5 (writable n sQT (by decide) (by decide))).mono ?_
    rintro m6 _ ⟨rfl, hR6⟩
    have hone : σ1.v vONE = 1 := hR1.one
    refine ⟨by omega, _, hR6, ?_, fun h => by omega, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [hσ5, hσ4, hσ3, hσ2]
      exact ((((hF1.setA aVS _ _ (Or.inl rfl)).setV sP _ (Or.inr (Or.inl rfl))).setA aPAR _ _
        (Or.inr (Or.inl rfl))).setA aQ _ _ (Or.inr (Or.inr rfl))).setV sQT _ (Or.inr (Or.inr rfl))
    · rw [hσ5, hσ4, hσ3, hσ2]; simp [e1a, e1 sY (by decide), hone]
    · rw [hσ5, hσ4, hσ3, hσ2]; simp [e1a, e1 sY (by decide), e1 sX (by decide), hone]
    · rw [hσ5, hσ4, hσ3, hσ2]; simp [e1a, e1 sY (by decide), e1 sQT (by decide)]
    · rw [hσ5, hσ4, hσ3, hσ2]; simp [e1 sQT (by decide)]
  · refine Runs.skip ?_
    rw [cLe_eval hL hR1 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), e1T,
      e1 vZ (by decide), hZ] at hc
    exact ⟨by omega, σ1, hR1, hF1, fun _ => ⟨fun A => by rw [e1a], e1 sQT (by decide)⟩,
      fun h => absurd (le_of_eq h) hc⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS2.lean =====
section
/-! # The BFS invariant -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

section
variable (n : ℕ) (edge : Fin n → Fin n → Bool) (i : ℕ)

open Classical in
structure BInv (σ0 σ : AState) : Prop where
  qt : σ.v sQT ≤ 2 * n
  qh : σ.v sQH ≤ σ.v sQT
  qlt : ∀ k < σ.v sQT, σ.a aQ k < 2 * n
  qinj : ∀ k < σ.v sQT, ∀ k' < σ.v sQT, σ.a aQ k = σ.a aQ k' → k = k'
  vs : ∀ x < 2 * n, σ.a aVS x = if ∃ k < σ.v sQT, σ.a aQ k = x then 1 else 0
  par : ∀ k < σ.v sQT,
    (σ.a aPAR (σ.a aQ k) = 0 ∧ σ.a aQ k < n ∧ (netOf n edge σ0 i).pa (σ.a aQ k) ∧
      (netOf n edge σ0 i).inH (σ.a aQ k)) ∨
    ∃ k' < k, σ.a aPAR (σ.a aQ k) = σ.a aQ k' + 1 ∧
      Flow.Res (netOf n edge σ0 i) (FS σ0) (dec n (σ.a aQ k')) (dec n (σ.a aQ k))
  vH : ∀ k < σ.v sQT, (netOf n edge σ0 i).inH (dec n (σ.a aQ k)).1
  src : ∀ v < n, (netOf n edge σ0 i).pa v → (netOf n edge σ0 i).inH v → σ.a aVS v = 1
  cl : σ.v sRCH = 0 → ∀ k < σ.v sQH, ∀ y < 2 * n,
    Flow.Res (netOf n edge σ0 i) (FS σ0) (dec n (σ.a aQ k)) (dec n y) → σ.a aVS y = 1
  nopb : σ.v sRCH = 0 → ∀ k < σ.v sQH, n ≤ σ.a aQ k → ¬ (netOf n edge σ0 i).pb (σ.a aQ k - n)
  rch : σ.v sRCH ≤ 1
  rchE : σ.v sRCH = 1 → σ.v sE < n ∧ (netOf n edge σ0 i).pb (σ.v sE) ∧ σ.a aVS (n + σ.v sE) = 1

end

theorem vs_le_one {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState}
    (hB : BInv n edge i σ0 σ) {x : ℕ} (hx : x < 2 * n) : σ.a aVS x ≤ 1 := by
  rw [hB.vs x hx]; split_ifs <;> omega

/-- Pigeonhole: an unvisited node leaves room in the queue. -/
theorem qt_lt_of_unvisited {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState}
    (hB : BInv n edge i σ0 σ) {y : ℕ} (hy : y < 2 * n) (h0 : σ.a aVS y = 0) : σ.v sQT < 2 * n := by
  classical
  have hy' : ¬ ∃ k < σ.v sQT, σ.a aQ k = y := by
    intro h; rw [hB.vs y hy, if_pos h] at h0; exact absurd h0 one_ne_zero
  have hsub : (Finset.range (σ.v sQT)).image (σ.a aQ) ⊆ (Finset.range (2 * n)).erase y := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact Finset.mem_erase.2 ⟨fun e => hy' ⟨k, hk, e⟩, Finset.mem_range.2 (hB.qlt k hk)⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (fun k hk k' hk' e => hB.qinj k (by simpa using hk) k'
    (by simpa using hk') e), Finset.card_range, Finset.card_erase_of_mem (by simpa using hy),
    Finset.card_range] at h1
  omega

/-- The variables and arrays the BFS may change. -/
def SpVar (x : ℕ) : Prop := 48 ≤ x ∧ x < 79 ∨ 86 ≤ x ∧ x < 98
def BArr' (A : ℕ) : Prop := A = aVS ∨ A = aPAR ∨ A = aQ

theorem netOf_congr {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ σ' : AState}
    (h1 : σ'.a aOWN = σ.a aOWN) (h2 : σ'.a aLAB = σ.a aLAB) : netOf n edge σ' i = netOf n edge σ i := by
  unfold netOf; rw [h1, h2]

/-- Push preserves the invariant (pure part). -/
theorem binv_push {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ σ' : AState}
    (hB : BInv n edge i σ0 σ) (hqh : σ.v sQH < σ.v sQT) (hX : σ.v sX = σ.a aQ (σ.v sQH))
    (hy : σ.v sY < 2 * n)
    (hres : Flow.Res (netOf n edge σ0 i) (FS σ0) (dec n (σ.v sX)) (dec n (σ.v sY)))
    (hyH : (netOf n edge σ0 i).inH (dec n (σ.v sY)).1)
    (hF : Frame PushVar BArr σ σ')
    (h1 : σ.a aVS (σ.v sY) = 1 → (∀ A, σ'.a A = σ.a A) ∧ σ'.v sQT = σ.v sQT)
    (h0 : σ.a aVS (σ.v sY) = 0 →
        σ'.a aVS = Function.update (σ.a aVS) (σ.v sY) 1 ∧
        σ'.a aPAR = Function.update (σ.a aPAR) (σ.v sY) (σ.v sX + 1) ∧
        σ'.a aQ = Function.update (σ.a aQ) (σ.v sQT) (σ.v sY) ∧
        σ'.v sQT = σ.v sQT + 1) :
    BInv n edge i σ0 σ' := by
  classical
  have eQH : σ'.v sQH = σ.v sQH := hF.v sQH (by simp [PushVar])
  have eR : σ'.v sRCH = σ.v sRCH := hF.v sRCH (by simp [PushVar])
  have eE : σ'.v sE = σ.v sE := hF.v sE (by simp [PushVar])
  rcases Nat.lt_or_ge (σ.a aVS (σ.v sY)) 1 with hv | hv
  · -- new node
    have hv0 : σ.a aVS (σ.v sY) = 0 := by omega
    obtain ⟨eVS, ePAR, eQ, eQT⟩ := h0 hv0
    have hqt := qt_lt_of_unvisited hB hy hv0
    have hnot : ∀ k < σ.v sQT, σ.a aQ k ≠ σ.v sY := by
      intro k hk e
      rw [hB.vs _ hy, if_pos ⟨k, hk, e⟩] at hv0; exact one_ne_zero hv0
    have hQ : ∀ k, σ'.a aQ k = if k = σ.v sQT then σ.v sY else σ.a aQ k := by
      intro k; rw [eQ, Function.update_apply]
    have hVS : ∀ x, σ'.a aVS x = if x = σ.v sY then 1 else σ.a aVS x := by
      intro x; rw [eVS, Function.update_apply]
    have hPAR : ∀ x, σ'.a aPAR x = if x = σ.v sY then σ.v sX + 1 else σ.a aPAR x := by
      intro x; rw [ePAR, Function.update_apply]
    have hQold : ∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k := fun k hk => by rw [hQ, if_neg (by omega)]
    refine ⟨by rw [eQT]; omega, by rw [eQH, eQT]; have := hB.qh; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [eR]; exact hB.rch, ?_⟩
    · intro k hk; rw [eQT] at hk; rw [hQ]; split_ifs; exact hy; exact hB.qlt k (by omega)
    · intro k hk k' hk' e; rw [eQT] at hk hk'; rw [hQ, hQ] at e
      split_ifs at e with h1 h2 h2
      · omega
      · exact absurd e.symm (hnot k' (by omega))
      · exact absurd e (hnot k (by omega))
      · exact hB.qinj k (by omega) k' (by omega) e
    · intro x hx; rw [hVS, eQT]
      by_cases hxy : x = σ.v sY
      · rw [if_pos hxy, if_pos ⟨σ.v sQT, by omega, by rw [hQ, if_pos rfl, hxy]⟩]
      · rw [if_neg hxy, hB.vs x hx]
        congr 1; apply propext; constructor
        · rintro ⟨k, hk, e⟩; exact ⟨k, by omega, by rw [hQold k hk]; exact e⟩
        · rintro ⟨k, hk, e⟩
          by_cases hk' : k = σ.v sQT
          · rw [hQ, if_pos hk'] at e; exact absurd e.symm hxy
          · exact ⟨k, by omega, by rw [← hQold k (by omega)]; exact e⟩
    · intro k hk; rw [eQT] at hk
      by_cases hk' : k = σ.v sQT
      · subst hk'
        right
        refine ⟨σ.v sQH, hqh, ?_, ?_⟩
        · rw [hQold (σ.v sQH) hqh, hQ (σ.v sQT), if_pos rfl, hPAR, if_pos rfl, ← hX]
        · rw [hQold (σ.v sQH) hqh, hQ (σ.v sQT), if_pos rfl, ← hX]
          exact hres
      · have hk2 : k < σ.v sQT := by omega
        rw [hQold k hk2, hPAR, if_neg (hnot k hk2)]
        rcases hB.par k hk2 with h | ⟨k', hk', e1, e2⟩
        · exact Or.inl h
        · exact Or.inr ⟨k', hk', by rw [hQold k' (by omega)]; exact e1,
            by rw [hQold k' (by omega)]; exact e2⟩
    · intro k hk; rw [eQT] at hk
      by_cases hk' : k = σ.v sQT
      · subst hk'; rw [hQ, if_pos rfl]; exact hyH
      · rw [hQold k (by omega)]; exact hB.vH k (by omega)
    · intro v hv hpa hin; rw [hVS]; split_ifs; rfl; exact hB.src v hv hpa hin
    · intro hr k hk y hy' hr'; rw [eR] at hr; rw [eQH] at hk
      rw [hQold k (by have := hB.qh; omega)] at hr'
      rw [hVS]; split_ifs; rfl; exact hB.cl hr k hk y hy' hr'
    · intro hr k hk hn; rw [eR] at hr; rw [eQH] at hk
      rw [hQold k (by have := hB.qh; omega)] at hn ⊢
      exact hB.nopb hr k hk hn
    · intro hr; rw [eR] at hr; rw [eE, hVS]
      obtain ⟨a1, a2, a3⟩ := hB.rchE hr
      exact ⟨a1, a2, by split_ifs; rfl; exact a3⟩
  · -- already visited: nothing changes but scratch variables
    have hv1 : σ.a aVS (σ.v sY) = 1 := le_antisymm (vs_le_one hB hy) hv
    obtain ⟨ea, eQT⟩ := h1 hv1
    exact ⟨by rw [eQT]; exact hB.qt, by rw [eQT, eQH]; exact hB.qh,
      by simp only [eQT, ea]; exact hB.qlt, by simp only [eQT, ea]; exact hB.qinj,
      by simp only [eQT, ea]; exact hB.vs, by simp only [eQT, ea]; exact hB.par,
      by simp only [eQT, ea]; exact hB.vH,
      by simp only [ea]; exact hB.src, by simp only [eR, eQH, ea]; exact hB.cl,
      by simp only [eR, eQH, ea]; exact hB.nopb,
      by rw [eR]; exact hB.rch, by simp only [eR, eE, ea]; exact hB.rchE⟩

theorem binv_congr {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ σ' : AState}
    (hB : BInv n edge i σ0 σ) (ha : σ'.a = σ.a) (h1 : σ'.v sQT = σ.v sQT) (h2 : σ'.v sQH = σ.v sQH)
    (h3 : σ'.v sRCH = σ.v sRCH) (h4 : σ'.v sE = σ.v sE) : BInv n edge i σ0 σ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ha, h1, h2, h3, h4] <;>
    assumption

theorem binv_setV {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState}
    (hB : BInv n edge i σ0 σ) (x c : ℕ) (h1 : x ≠ sQT) (h2 : x ≠ sQH) (h3 : x ≠ sRCH) (h4 : x ≠ sE) :
    BInv n edge i σ0 (σ.setV x c) :=
  binv_congr hB rfl (by simp [Function.update_of_ne h1.symm]) (by simp [Function.update_of_ne h2.symm])
    (by simp [Function.update_of_ne h3.symm]) (by simp [Function.update_of_ne h4.symm])

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS3.lean =====
section
/-! # BFS: one push step with its invariant -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem runs_pushStep {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState} (σ : AState)
    (m : Mem) (hR : Rel (layout n) σ m) (hB : BInv n edge i σ0 σ) (hZ : σ.v vZ = 0)
    (hqh : σ.v sQH < σ.v sQT) (hX : σ.v sX = σ.a aQ (σ.v sQH)) (hy : σ.v sY < 2 * n)
    (hres : Flow.Res (netOf n edge σ0 i) (FS σ0) (dec n (σ.v sX)) (dec n (σ.v sY)))
    (hyH : (netOf n edge σ0 i).inH (dec n (σ.v sY)).1) :
    Runs (pushStmt n) m (fun m' k => k ≤ 14 ∧ ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧
      Frame PushVar BArr σ σ' ∧ σ'.a aVS (σ.v sY) = 1 ∧
      (∀ z, σ.a aVS z = 1 → σ'.a aVS z = 1) ∧ σ.v sQT ≤ σ'.v sQT ∧
      ∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k) := by
  refine (runs_push n σ m hR hZ hy (fun h => qt_lt_of_unvisited hB hy h) (vs_le_one hB hy)).mono ?_
  rintro m' k ⟨hk, σ', hR', hF, h1, h0⟩
  refine ⟨hk, σ', hR', binv_push hB hqh hX hy hres hyH hF h1 h0, hF, ?_, ?_, ?_, ?_⟩
  · rcases Nat.lt_or_ge (σ.a aVS (σ.v sY)) 1 with hv | hv
    · rw [(h0 (by omega)).1]; simp
    · have hv1 : σ.a aVS (σ.v sY) = 1 := le_antisymm (vs_le_one hB hy) hv
      rw [(h1 hv1).1 aVS]; exact hv1
  · intro z hz
    rcases Nat.lt_or_ge (σ.a aVS (σ.v sY)) 1 with hv | hv
    · rw [(h0 (by omega)).1, Function.update_apply]; split_ifs; rfl; exact hz
    · have hv1 : σ.a aVS (σ.v sY) = 1 := le_antisymm (vs_le_one hB hy) hv
      rw [(h1 hv1).1 aVS]; exact hz
  · rcases Nat.lt_or_ge (σ.a aVS (σ.v sY)) 1 with hv | hv
    · rw [(h0 (by omega)).2.2.2]; omega
    · have hv1 : σ.a aVS (σ.v sY) = 1 := le_antisymm (vs_le_one hB hy) hv
      rw [(h1 hv1).2]
  · intro k hk
    rcases Nat.lt_or_ge (σ.a aVS (σ.v sY)) 1 with hv | hv
    · rw [(h0 (by omega)).2.2.1, Function.update_of_ne (by omega)]
    · have hv1 : σ.a aVS (σ.v sY) = 1 := le_antisymm (vs_le_one hB hy) hv
      rw [(h1 hv1).1 aQ]

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS4.lean =====
section
/-! # BFS: processing an in-copy -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem dec_lt {n x : ℕ} (h : x < n) : dec n x = (x, false) := by simp [dec, h]
theorem dec_ge {n u : ℕ} : dec n (n + u) = (u, true) := by simp [dec]

def inBody (n : ℕ) : Stmt :=
  let L := layout n
  L.geta sT aFV sX ;;
  .ite (L.cLe sT vZ) (L.addv sY vN sX ;; pushStmt n) .skip ;;
  L.geta sP aPRD sX ;;
  .ite (L.cGt sP vONE) (L.decv sP ;; L.decv sP ;; L.addv sY vN sP ;; pushStmt n) .skip

/-- Context of one BFS: the arrays it reads are those of `σ0`. -/
structure BCtx (n : ℕ) (σ0 σ : AState) : Prop where
  N : σ.v vN = n
  Z : σ.v vZ = 0
  ONE : σ.v vONE = 1
  fv : σ.a aFV = σ0.a aFV
  prd : σ.a aPRD = σ0.a aPRD
  suc : σ.a aSUC = σ0.a aSUC
  lab : σ.a aLAB = σ0.a aLAB
  own : σ.a aOWN = σ0.a aOWN
  nb : σ.a aNB = σ0.a aNB
  deg : σ.a aDEG = σ0.a aDEG
  row : σ.a aROW = σ0.a aROW
  ni : σ.v vNI = σ0.v vNI

theorem BCtx.frame {n : ℕ} {σ0 σ σ' : AState} (hC : BCtx n σ0 σ) {VP AP : ℕ → Prop}
    (hF : Frame VP AP σ σ') (hv : ∀ x, VP x → SpVar x) (ha : ∀ A, AP A → BArr A) : BCtx n σ0 σ' := by
  have hv' : ∀ x, ¬ SpVar x → σ'.v x = σ.v x := fun x hx => hF.v x (fun h => hx (hv x h))
  have ha' : ∀ A, ¬ BArr A → σ'.a A = σ.a A := fun A hA => hF.a A (fun h => hA (ha A h))
  exact ⟨by rw [hv' vN (by unfold SpVar; decide)]; exact hC.N, by rw [hv' vZ (by unfold SpVar; decide)]; exact hC.Z,
    by rw [hv' vONE (by unfold SpVar; decide)]; exact hC.ONE,
    by rw [ha' aFV (by simp [BArr])]; exact hC.fv, by rw [ha' aPRD (by simp [BArr])]; exact hC.prd,
    by rw [ha' aSUC (by simp [BArr])]; exact hC.suc, by rw [ha' aLAB (by simp [BArr])]; exact hC.lab,
    by rw [ha' aOWN (by simp [BArr])]; exact hC.own, by rw [ha' aNB (by simp [BArr])]; exact hC.nb,
    by rw [ha' aDEG (by simp [BArr])]; exact hC.deg, by rw [ha' aROW (by simp [BArr])]; exact hC.row,
    by rw [hv' vNI (by unfold SpVar; decide)]; exact hC.ni⟩

theorem pushVar_sp (x : ℕ) (h : PushVar x) : SpVar x := by
  rcases h with h | h | h <;> subst h <;> unfold SpVar <;> decide

def InVar (x : ℕ) : Prop := x = sT ∨ x = sP ∨ x = sQT ∨ x = sY

theorem runs_inBody {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState} (σ : AState)
    (m : Mem) (hR : Rel (layout n) σ m) (hB : BInv n edge i σ0 σ) (hC : BCtx n σ0 σ)
    (hFl : Flow.Inv n (netOf n edge σ0 i) (FS σ0))
    (hqh : σ.v sQH < σ.v sQT) (hX : σ.v sX = σ.a aQ (σ.v sQH)) (hxn : σ.v sX < n) :
    Runs (inBody n) m (fun m' k => k ≤ 60 ∧ ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧
      Frame InVar BArr σ σ' ∧ σ.v sQT ≤ σ'.v sQT ∧ (∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k) ∧
      ∀ y < 2 * n, Flow.Res (netOf n edge σ0 i) (FS σ0) (dec n (σ.v sX)) (dec n y) → σ'.a aVS y = 1) := by
  have hL := layout_wf n
  set L := layout n
  set x := σ.v sX
  have hxH : (netOf n edge σ0 i).inH x := by
    have := hB.vH _ hqh; rw [← hX, dec_lt hxn] at this; exact this
  unfold inBody
  refine (runs_geta hL hR (writable n sT (by decide) (by decide))
    (show aFV < (layout n).na by rw [na_layout]; decide) (nv_lt n sX (by decide))
    (by rw [asize_hi n aFV (by decide) (by decide)]; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have hF1 : Frame InVar BArr σ σ1 := by rw [hσ1]; exact Frame.of_setV _ _ (Or.inl rfl)
  have hB1 : BInv n edge i σ0 σ1 := by rw [hσ1]; exact binv_setV hB sT _ (by decide) (by decide) (by decide) (by decide)
  have e1 : ∀ y, y ≠ sT → σ1.v y = σ.v y := fun y hy => by rw [hσ1]; simp [Function.update_of_ne hy]
  have e1a : σ1.a = σ.a := by rw [hσ1]; rfl
  have e1T : σ1.v sT = σ0.a aFV x := by rw [hσ1]; simp [hC.fv]; rfl
  have hC1 : BCtx n σ0 σ1 := hC.frame hF1 (fun y hy => by
    rcases hy with h | h | h | h <;> subst h <;> unfold SpVar <;> decide) (fun A h => h)
  -- first branch: the arc to the own out-copy
  have hite1 : Runs (.ite ((layout n).cLe sT vZ) ((layout n).addv sY vN sX ;; pushStmt n) .skip) m1
      (fun m' k => k ≤ 18 ∧ ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧ Frame InVar BArr σ σ' ∧
        σ'.v sQH = σ.v sQH ∧ σ'.v sX = x ∧ σ.v sQT ≤ σ'.v sQT ∧
        (∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k) ∧
        (σ0.a aFV x = 0 → σ'.a aVS (n + x) = 1)) := by
    refine Runs.ite (fun hc => ?_) (fun hc => ?_)
    · rw [cLe_eval hL hR1 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), e1T,
        e1 vZ (by decide), hC.Z] at hc
      refine (runs_addv hL hR1 (writable n sY (by decide) (by decide)) (nv_lt n vN (by decide))
        (nv_lt n sX (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
      have e2 : ∀ y, y ≠ sY → σ2.v y = σ1.v y := fun y hy => by rw [hσ2]; simp [Function.update_of_ne hy]
      have e2Y : σ2.v sY = n + x := by
        rw [hσ2]; simp [e1 vN (by decide), e1 sX (by decide), hC.N, x]
      have e2a : σ2.a = σ.a := by rw [hσ2]; exact e1a
      have hB2 : BInv n edge i σ0 σ2 := by rw [hσ2]; exact binv_setV hB1 sY _ (by decide) (by decide) (by decide) (by decide)
      have hX2 : σ2.v sX = σ2.a aQ (σ2.v sQH) := by
        rw [e2 sX (by decide), e2 sQH (by decide), e1 sX (by decide), e1 sQH (by decide), e2a]; exact hX
      refine (runs_pushStep σ2 m2 hR2 hB2 (by rw [e2 vZ (by decide), e1 vZ (by decide)]; exact hC.Z)
        (by rw [e2 sQH (by decide), e2 sQT (by decide), e1 sQH (by decide), e1 sQT (by decide)]; exact hqh)
        hX2 (by rw [e2Y]; omega) ?_ ?_).mono ?_
      · rw [e2Y, e2 sX (by decide), e1 sX (by decide), dec_lt hxn, dec_ge]
        exact Or.inl ⟨rfl, by simpa [FS] using hc, hxH⟩
      · rw [e2Y, dec_ge]; exact hxH
      · rintro m3 k3 ⟨hk3, σ3, hR3, hB3, hF3, hV3, -, hqt3, hQ3⟩
        refine ⟨by omega, σ3, hR3, hB3, ?_, ?_, ?_, ?_, ?_, fun _ => by rw [← e2Y]; exact hV3⟩
        · refine hF1.trans (Frame.trans ?_ (hF3.mono (fun y hy => by
            rcases hy with h | h | h <;> simp [InVar, h]) (fun A h => h)))
          rw [hσ2]; exact Frame.of_setV _ _ (by simp [InVar])
        · rw [hF3.v sQH (by simp [PushVar]), e2 sQH (by decide), e1 sQH (by decide)]
        · rw [hF3.v sX (by simp [PushVar]), e2 sX (by decide), e1 sX (by decide)]
        · rw [e2 sQT (by decide), e1 sQT (by decide)] at hqt3; exact hqt3
        · intro k hk
          rw [hQ3 k (by rw [e2 sQT (by decide), e1 sQT (by decide)]; exact hk), e2a]
    · refine Runs.skip ⟨by omega, σ1, hR1, hB1, hF1, e1 sQH (by decide), e1 sX (by decide),
        by rw [e1 sQT (by decide)], fun k _ => by rw [e1a], fun h => ?_⟩
      rw [cLe_eval hL hR1 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), e1T,
        e1 vZ (by decide), hC.Z] at hc
      omega
  refine hite1.then ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, hB3, hF3, hqh3, hx3, hqt3, hQ3, hV3⟩
  have hC3 : BCtx n σ0 σ3 := hC.frame hF3 (fun y hy => by
    rcases hy with h | h | h | h <;> subst h <;> unfold SpVar <;> decide) (fun A h => h)
  refine (runs_geta hL hR3 (writable n sP (by decide) (by decide))
    (show aPRD < (layout n).na by rw [na_layout]; decide) (nv_lt n sX (by decide))
    (by rw [asize_hi n aPRD (by decide) (by decide), hx3]; omega)).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
  have e4 : ∀ y, y ≠ sP → σ4.v y = σ3.v y := fun y hy => by rw [hσ4]; simp [Function.update_of_ne hy]
  have e4a : σ4.a = σ3.a := by rw [hσ4]; rfl
  have e4P : σ4.v sP = σ0.a aPRD x := by rw [hσ4]; simp [hC3.prd, hx3]
  have hB4 : BInv n edge i σ0 σ4 := by rw [hσ4]; exact binv_setV hB3 sP _ (by decide) (by decide) (by decide) (by decide)
  have hF4 : Frame InVar BArr σ σ4 := by rw [hσ4]; exact hF3.setV _ _ (by simp [InVar])
  have hpl : σ0.a aPRD x < n + 2 := hFl.pred_lt x hxn
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR4 (nv_lt n sP (by decide)) (nv_lt n vONE (by decide)), e4P,
      e4 vONE (by decide), hC3.ONE] at hc
    refine (runs_decv hL hR4 (writable n sP (by decide) (by decide))).then ?_
    rintro m5 _ ⟨rfl, hR5⟩
    refine (runs_decv hL hR5 (writable n sP (by decide) (by decide))).then ?_
    rintro m6 _ ⟨rfl, hR6⟩
    refine (runs_addv hL hR6 (writable n sY (by decide) (by decide)) (nv_lt n vN (by decide))
      (nv_lt n sP (by decide))).then ?_
    rintro m7 _ ⟨rfl, hR7⟩
    obtain ⟨σ7, hσ7, hR7⟩ := hR7.gen
    have e7 : ∀ y, y ≠ sP → y ≠ sY → σ7.v y = σ4.v y := fun y h1 h2 => by
      rw [hσ7]; simp [Function.update_of_ne h1, Function.update_of_ne h2]
    have e7Y : σ7.v sY = n + (σ0.a aPRD x - 2) := by
      rw [hσ7]; simp [e4 vN (by decide), hC3.N, e4P]; omega
    have e7a : σ7.a = σ3.a := by rw [hσ7]; exact e4a
    have hB7 : BInv n edge i σ0 σ7 := by
      rw [hσ7]
      exact binv_setV (binv_setV (binv_setV hB4 sP _ (by decide) (by decide) (by decide) (by decide))
        sP _ (by decide) (by decide) (by decide) (by decide)) sY _ (by decide) (by decide) (by decide) (by decide)
    have hF7 : Frame InVar BArr σ σ7 := by
      rw [hσ7]; exact ((hF4.setV _ _ (by simp [InVar])).setV _ _ (by simp [InVar])).setV _ _
        (by simp [InVar])
    have hu : σ0.a aPRD x - 2 < n := by omega
    have hpe : σ0.a aPRD x = (σ0.a aPRD x - 2) + 2 := by omega
    have huH : (netOf n edge σ0 i).inH (σ0.a aPRD x - 2) := by
      have hs := (hFl.link _ hu x hxn).2 (by simpa [FS] using hpe)
      exact hFl.inH _ hu ((hFl.succ_iff _ hu).2 (by rw [hs]; omega))
    refine (runs_pushStep σ7 m7 hR7 hB7 (by rw [e7 vZ (by decide) (by decide), e4 vZ (by decide)]; exact hC3.Z)
      (by rw [e7 sQH (by decide) (by decide), e7 sQT (by decide) (by decide), e4 sQH (by decide),
        e4 sQT (by decide), hqh3]; omega)
      (by rw [e7 sX (by decide) (by decide), e7 sQH (by decide) (by decide), e4 sX (by decide),
        e4 sQH (by decide), e7a, hx3, hqh3, hQ3 _ hqh]; exact hX)
      (by rw [e7Y]; omega) ?_ ?_).mono ?_
    · rw [e7Y, e7 sX (by decide) (by decide), e4 sX (by decide), hx3, dec_lt hxn, dec_ge]
      exact Or.inr (by simpa [FS] using hpe)
    · rw [e7Y, dec_ge]; exact huH
    · rintro m8 k8 ⟨hk8, σ8, hR8, hB8, hF8, hV8, hmono8, hqt8, hQ8⟩
      have q7 : σ7.v sQT = σ3.v sQT := by rw [e7 sQT (by decide) (by decide), e4 sQT (by decide)]
      refine ⟨by omega, σ8, hR8, hB8, hF7.trans (hF8.mono (fun y hy => by
        rcases hy with h | h | h <;> simp [InVar, h]) (fun A h => h)), by omega,
        fun k hk => by rw [hQ8 k (by omega), e7a, hQ3 k hk], ?_⟩
      intro y hy hres
      rcases Nat.lt_or_ge y n with hyn | hyn
      · rw [dec_lt hyn, dec_lt hxn] at hres; exact absurd hres (by simp [Flow.Res])
      · obtain ⟨u, rfl⟩ : ∃ u, y = n + u := ⟨y - n, by omega⟩
        rw [dec_ge, dec_lt hxn] at hres
        rcases hres with ⟨rfl, h0, -⟩ | hp
        · apply hmono8; rw [e7a]; exact hV3 (by simpa [FS] using h0)
        · have : u = σ0.a aPRD x - 2 := by simp [FS] at hp; omega
          subst this; rw [← e7Y]; exact hV8
  · rw [cGt_eval hL hR4 (nv_lt n sP (by decide)) (nv_lt n vONE (by decide)), e4P,
      e4 vONE (by decide), hC3.ONE] at hc
    refine Runs.skip ⟨by omega, σ4, hR4, hB4, hF4, by rw [e4 sQT (by decide)]; exact hqt3,
      fun k hk => by rw [e4a, hQ3 k hk], ?_⟩
    intro y hy hres
    rcases Nat.lt_or_ge y n with hyn | hyn
    · rw [dec_lt hyn, dec_lt hxn] at hres; exact absurd hres (by simp [Flow.Res])
    · obtain ⟨u, rfl⟩ : ∃ u, y = n + u := ⟨y - n, by omega⟩
      rw [dec_ge, dec_lt hxn] at hres
      rcases hres with ⟨rfl, h0, -⟩ | hp
      · rw [e4a]; exact hV3 (by simpa [FS] using h0)
      · simp [FS] at hp; omega

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS5.lean =====
section
/-! # BFS: membership test for the flow network `H` -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem asize_OWN (n : ℕ) : (layout n).asize aOWN = n := by
  simp [layout, asize, hsize, NA, aADJ, aNB, aPATCH, aPOW, aOWN]

theorem upd_ne {σ : AState} {x y c : ℕ} (h : x ≠ y) : (σ.setV y c).v x = σ.v x := by
  simp [Function.update_of_ne h]

theorem upd_eq {σ : AState} {x c : ℕ} : (σ.setV x c).v x = c := by simp

/-- `sC := [sU ∈ H]`, i.e. `OWN[u] = NI ∨ LAB[u] ∈ {1,2}`. -/
def flagStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.setv sC 0 ;;
  L.geta sT aLAB sU ;;
  .ite (L.cGt sT vZ) (L.decv sT ;; .ite (L.cLe sT vONE) (L.setv sC 1) .skip) .skip ;;
  L.geta sT aOWN sU ;;
  .ite (L.cLe sT vNI) (.ite (L.cLe vNI sT) (L.setv sC 1) .skip) .skip

def FlagVar (x : ℕ) : Prop := x = sT ∨ x = sC
def NoArr (_ : ℕ) : Prop := False

theorem runs_flag {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hONE : σ.v vONE = 1) (hu : σ.v sU < n) :
    Runs (flagStmt n) m (fun m' k => k ≤ 16 ∧ ∃ σ', Rel (layout n) σ' m' ∧ Frame FlagVar NoArr σ σ' ∧
      (0 < σ'.v sC ↔ (σ.a aOWN (σ.v sU) = σ.v vNI ∨ σ.a aLAB (σ.v sU) = 1 ∨
        σ.a aLAB (σ.v sU) = 2))) := by
  have hL := layout_wf n
  unfold flagStmt
  have nT : ¬ FlagVar vZ := by unfold FlagVar; decide
  have nO : ¬ FlagVar vONE := by unfold FlagVar; decide
  have nU : ¬ FlagVar sU := by unfold FlagVar; decide
  have nI : ¬ FlagVar vNI := by unfold FlagVar; decide
  refine (runs_setv hL hR (writable n sC (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have hF1 : Frame FlagVar NoArr σ σ1 := by rw [hσ1]; exact Frame.of_setV _ _ (Or.inr rfl)
  have c1 : σ1.v sC = 0 := by rw [hσ1]; simp
  refine (runs_geta hL hR1 (writable n sT (by decide) (by decide)) (arr_lt n aLAB (by decide))
    (nv_lt n sU (by decide))
    (by rw [asize_hi n aLAB (by decide) (by decide), hF1.v sU nU]; omega)).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have hF2 : Frame FlagVar NoArr σ σ2 := by rw [hσ2]; exact hF1.setV _ _ (Or.inl rfl)
  have t2 : σ2.v sT = σ.a aLAB (σ.v sU) := by
    rw [hσ2, upd_eq, hF1.a aLAB id, hF1.v sU nU]
  have c2 : σ2.v sC = 0 := by rw [hσ2, upd_ne (by decide), c1]
  have hite : Runs (.ite ((layout n).cGt sT vZ) ((layout n).decv sT ;;
      .ite ((layout n).cLe sT vONE) ((layout n).setv sC 1) .skip) .skip) m2
      (fun m' k => k ≤ 6 ∧ ∃ σ', Rel (layout n) σ' m' ∧ Frame FlagVar NoArr σ σ' ∧
        (0 < σ'.v sC ↔ (σ.a aLAB (σ.v sU) = 1 ∨ σ.a aLAB (σ.v sU) = 2))) := by
    refine Runs.ite (fun hc => ?_) (fun hc => ?_)
    · rw [cGt_eval hL hR2 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), t2, hF2.v vZ nT, hZ] at hc
      refine (runs_decv hL hR2 (writable n sT (by decide) (by decide))).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
      have hF3 : Frame FlagVar NoArr σ σ3 := by rw [hσ3]; exact hF2.setV _ _ (Or.inl rfl)
      have t3 : σ3.v sT = σ.a aLAB (σ.v sU) - 1 := by
        rw [hσ3, upd_eq, t2]
      have c3 : σ3.v sC = 0 := by rw [hσ3, upd_ne (by decide), c2]
      refine Runs.ite (fun hc' => ?_) (fun hc' => ?_)
      · rw [cLe_eval hL hR3 (nv_lt n sT (by decide)) (nv_lt n vONE (by decide)), t3, hF3.v vONE nO,
          hONE] at hc'
        refine (runs_setv hL hR3 (writable n sC (by decide) (by decide)) 1).mono ?_
        rintro m4 k ⟨rfl, hR4⟩
        refine ⟨by omega, _, hR4, hF3.setV _ _ (Or.inr rfl), ?_⟩
        rw [upd_eq]; constructor <;> intro <;> omega
      · rw [cLe_eval hL hR3 (nv_lt n sT (by decide)) (nv_lt n vONE (by decide)), t3, hF3.v vONE nO,
          hONE] at hc'
        refine Runs.skip ⟨by omega, σ3, hR3, hF3, ?_⟩
        rw [c3]; constructor <;> intro h <;> omega
    · rw [cGt_eval hL hR2 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), t2, hF2.v vZ nT, hZ] at hc
      refine Runs.skip ⟨by omega, σ2, hR2, hF2, ?_⟩
      rw [c2]; constructor <;> intro h <;> omega
  refine hite.then ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, hF3, hc3⟩
  refine (runs_geta hL hR3 (writable n sT (by decide) (by decide)) (arr_lt n aOWN (by decide))
    (nv_lt n sU (by decide))
    (by rw [asize_OWN, hF3.v sU nU]; omega)).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
  have hF4 : Frame FlagVar NoArr σ σ4 := by rw [hσ4]; exact hF3.setV _ _ (Or.inl rfl)
  have t4 : σ4.v sT = σ.a aOWN (σ.v sU) := by
    rw [hσ4, upd_eq, hF3.a aOWN id, hF3.v sU nU]
  have c4 : σ4.v sC = σ3.v sC := by rw [hσ4, upd_ne (by decide)]
  have i4 : σ4.v vNI = σ.v vNI := hF4.v vNI nI
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cLe_eval hL hR4 (nv_lt n sT (by decide)) (nv_lt n vNI (by decide)), t4, i4] at hc
    refine Runs.ite (fun hc' => ?_) (fun hc' => ?_)
    · rw [cLe_eval hL hR4 (nv_lt n vNI (by decide)) (nv_lt n sT (by decide)), t4, i4] at hc'
      refine (runs_setv hL hR4 (writable n sC (by decide) (by decide)) 1).mono ?_
      rintro m5 k ⟨rfl, hR5⟩
      refine ⟨by omega, _, hR5, hF4.setV _ _ (Or.inr rfl), ?_⟩
      rw [upd_eq]; exact ⟨fun _ => Or.inl (by omega), fun _ => by omega⟩
    · rw [cLe_eval hL hR4 (nv_lt n vNI (by decide)) (nv_lt n sT (by decide)), t4, i4] at hc'
      refine Runs.skip ⟨by omega, σ4, hR4, hF4, ?_⟩
      rw [c4, hc3]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · omega
        · exact h
  · rw [cLe_eval hL hR4 (nv_lt n sT (by decide)) (nv_lt n vNI (by decide)), t4, i4] at hc
    refine Runs.skip ⟨by omega, σ4, hR4, hF4, ?_⟩
    rw [c4, hc3]
    constructor
    · intro h; exact Or.inr h
    · rintro (h | h)
      · omega
      · exact h

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS6.lean =====
section
/-! # BFS: scanning the neighbours of an out-copy -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

def scanBody (n : ℕ) : Stmt :=
  let L := layout n
  L.addv sU sR sJ ;; L.geta sU aNB sU ;; flagStmt n ;;
  .ite (L.cGt sC vZ) (L.addv sY vZ sU ;; pushStmt n) .skip

def SBVarS (x : ℕ) : Prop := x = sU ∨ x = sC ∨ x = sT ∨ x = sP ∨ x = sQT ∨ x = sY
def ScanVar (x : ℕ) : Prop := x = sJ ∨ SBVarS x

theorem sbVar_sp (x : ℕ) (h : SBVarS x) : SpVar x := by
  rcases h with h | h | h | h | h | h <;> subst h <;> unfold SpVar <;> decide

theorem scanVar_sp (x : ℕ) (h : ScanVar x) : SpVar x := by
  rcases h with h | h
  · subst h; unfold SpVar; decide
  · exact sbVar_sp x h

theorem mem_nbrs {n : ℕ} {edge : Fin n → Fin n → Bool} {v u : ℕ} :
    u ∈ nbrs n edge v ↔ u < n ∧ adjN n edge v u := by
  simp [nbrs, nbrsUpTo]

/-- Common hypotheses of the out-copy processing. -/
structure OCtx (n : ℕ) (edge : Fin n → Fin n → Bool) (i : ℕ) (σ0 : AState) (v : ℕ) (σ : AState) :
    Prop where
  C : BCtx n σ0 σ
  rows : ∀ u < n, RowOK n edge σ0 u
  ni : σ0.v vNI = i
  vn : v < n
  x : σ.v sX = n + v
  vH : (netOf n edge σ0 i).inH v
  qh : σ.v sQH < σ.v sQT
  hX : σ.v sX = σ.a aQ (σ.v sQH)

theorem runs_scanBody {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState} {v : ℕ}
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hB : BInv n edge i σ0 σ) (hO : OCtx n edge i σ0 v σ)
    (j : ℕ) (hj : j < (nbrs n edge v).length) (hjv : σ.v sJ = j) (hr : σ.v sR = v * n) :
    Runs (scanBody n) m (fun m' k => k ≤ 40 ∧ ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧
      Frame SBVarS BArr σ σ' ∧ σ'.v sJ = j ∧
      ((netOf n edge σ0 i).inH ((nbrs n edge v)[j]) → σ'.a aVS ((nbrs n edge v)[j]) = 1) ∧
      (∀ z, σ.a aVS z = 1 → σ'.a aVS z = 1) ∧ σ.v sQT ≤ σ'.v sQT ∧
      ∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k) := by
  have hL := layout_wf n
  unfold scanBody
  set u := (nbrs n edge v)[j] with hu
  have humem : u ∈ nbrs n edge v := List.getElem_mem hj
  obtain ⟨hun, hadj⟩ := mem_nbrs.1 humem
  have hlen := nbrs_length_le n edge v
  have hvn := hO.vn
  refine (runs_addv hL hR (writable n sU (by decide) (by decide)) (nv_lt n sR (by decide))
    (nv_lt n sJ (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have u1 : σ1.v sU = v * n + j := by rw [hσ1, upd_eq, hr, hjv]
  have hidx : v * n + j < n * n := by nlinarith
  refine (runs_geta hL hR1 (writable n sU (by decide) (by decide)) (arr_lt n aNB (by decide))
    (nv_lt n sU (by decide)) (by rw [asize_NB, u1]; exact hidx)).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have hF2 : Frame SBVarS BArr σ σ2 := by
    rw [hσ2, hσ1]; exact (Frame.of_setV _ _ (Or.inl rfl)).setV _ _ (Or.inl rfl)
  have hC2 : BCtx n σ0 σ2 := hO.C.frame hF2 sbVar_sp (fun A h => h)
  have u2 : σ2.v sU = u := by
    rw [hσ2, upd_eq, u1, hσ1, AState.setV_a, hO.C.nb, (hO.rows v hvn).nb j hj]
  have hB2 : BInv n edge i σ0 σ2 := by
    rw [hσ2, hσ1]
    exact binv_setV (binv_setV hB sU _ (by decide) (by decide) (by decide) (by decide)) sU _
      (by decide) (by decide) (by decide) (by decide)
  refine (runs_flag σ2 m2 hR2 hC2.Z hC2.ONE (by rw [u2]; exact hun)).then ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, hF3', hc3⟩
  have hF3 : Frame SBVarS BArr σ σ3 := hF2.trans (hF3'.mono (fun y hy => by
    rcases hy with h | h <;> simp [SBVarS, h]) (fun A h => h.elim))
  have hC3 : BCtx n σ0 σ3 := hO.C.frame hF3 sbVar_sp (fun A h => h)
  have e3a : σ3.a = σ2.a := funext fun A => hF3'.a A id
  have e3 : ∀ y, ¬ FlagVar y → σ3.v y = σ2.v y := hF3'.v
  have hB3 : BInv n edge i σ0 σ3 := binv_congr hB2 e3a (e3 _ (by unfold FlagVar; decide))
    (e3 _ (by unfold FlagVar; decide)) (e3 _ (by unfold FlagVar; decide)) (e3 _ (by unfold FlagVar; decide))
  have hiff : 0 < σ3.v sC ↔ (netOf n edge σ0 i).inH u := by
    rw [hc3, u2, hC2.own, hC2.lab, hC2.ni, hO.ni]
    simp only [netOf]; exact ⟨fun h => ⟨hun, h⟩, fun h => h.2⟩
  have j3 : σ3.v sJ = j := by rw [hF3.v sJ (by simp [SBVarS])]; exact hjv
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR3 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), hC3.Z] at hc
    have huH := hiff.1 hc
    refine (runs_addv hL hR3 (writable n sY (by decide) (by decide)) (nv_lt n vZ (by decide))
      (nv_lt n sU (by decide))).then ?_
    rintro m4 _ ⟨rfl, hR4⟩
    obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
    have hF4 : Frame SBVarS BArr σ σ4 := by rw [hσ4]; exact hF3.setV _ _ (by simp [SBVarS])
    have y4 : σ4.v sY = u := by
      rw [hσ4, upd_eq, hC3.Z, e3 sU (by unfold FlagVar; decide), u2]; simp
    have hB4 : BInv n edge i σ0 σ4 := by
      rw [hσ4]; exact binv_setV hB3 sY _ (by decide) (by decide) (by decide) (by decide)
    have hx4 : σ4.v sX = n + v := by rw [hF4.v sX (by simp [SBVarS])]; exact hO.x
    have hqh4 : σ4.v sQH = σ.v sQH := hF4.v sQH (by simp [SBVarS])
    have hqt4 : σ4.v sQT = σ.v sQT := by
      rw [hσ4, upd_ne (by decide), e3 sQT (by unfold FlagVar; decide), hσ2, hσ1]; simp
    have ha4 : σ4.a = σ.a := by rw [hσ4]; simp [e3a, hσ2, hσ1]
    refine (runs_pushStep σ4 m4 hR4 hB4 (by rw [hF4.v vZ (by simp [SBVarS])]; exact hO.C.Z)
      (by rw [hqh4, hqt4]; exact hO.qh) (by rw [hx4, hqh4, ha4, ← hO.x]; exact hO.hX)
      (by rw [y4]; omega) ?_ ?_).mono ?_
    · rw [hx4, y4, dec_ge, dec_lt hun]; exact Or.inl ⟨hadj, hO.vH, huH⟩
    · rw [y4, dec_lt hun]; exact huH
    · rintro m5 k5 ⟨hk5, σ5, hR5, hB5, hF5, hV5, hmono5, hqt5, hQ5⟩
      refine ⟨by omega, σ5, hR5, hB5, hF4.trans (hF5.mono (fun y hy => by
        rcases hy with h | h | h <;> simp [SBVarS, h]) (fun A h => h)), ?_, fun _ => by rw [← y4]; exact hV5,
        fun z hz => hmono5 z (by rw [ha4]; exact hz), by rw [← hqt4]; exact hqt5, fun k hk => ?_⟩
      · rw [hF5.v sJ (by simp [PushVar]), hF4.v sJ (by simp [SBVarS])]; exact hjv
      · rw [hQ5 k (by rw [hqt4]; exact hk), ha4]
  · rw [cGt_eval hL hR3 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), hC3.Z] at hc
    refine Runs.skip ⟨by omega, σ3, hR3, hB3, hF3, j3, fun h => absurd (hiff.2 h) hc, fun z hz => ?_,
      ?_, fun k _ => ?_⟩
    · rw [e3a, hσ2, hσ1]; simpa using hz
    · rw [e3 sQT (by unfold FlagVar; decide), hσ2, hσ1]; simp
    · rw [e3a, hσ2, hσ1]; simp

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS7.lean =====
section
/-! # BFS: the neighbour-scan loop -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

theorem OCtx.frame {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState} {v : ℕ}
    {σ σ' : AState} (hO : OCtx n edge i σ0 v σ) {VP : ℕ → Prop} (hF : Frame VP BArr σ σ')
    (hv : ∀ x, VP x → SpVar x) (hX : ¬ VP sX) (hQH : ¬ VP sQH) (hqt : σ.v sQT ≤ σ'.v sQT)
    (hQ : ∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k) : OCtx n edge i σ0 v σ' := by
  refine ⟨hO.C.frame hF hv (fun A h => h), hO.rows, hO.ni, hO.vn, ?_, hO.vH, ?_, ?_⟩
  · rw [hF.v sX hX]; exact hO.x
  · rw [hF.v sQH hQH]; exact lt_of_lt_of_le hO.qh hqt
  · rw [hF.v sX hX, hF.v sQH hQH, hQ _ hO.qh]; exact hO.hX

theorem runs_nbScan {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState} {v : ℕ}
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hB : BInv n edge i σ0 σ) (hO : OCtx n edge i σ0 v σ)
    (hr : σ.v sR = v * n) (hd : σ.v sD = (nbrs n edge v).length) :
    Runs ((layout n).forUpA sJ sD (scanBody n)) m (fun m' k => k ≤ 2 + 45 * (nbrs n edge v).length ∧
      ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧
      Frame ScanVar BArr σ σ' ∧
      (∀ u < n, adjN n edge v u → (netOf n edge σ0 i).inH u → σ'.a aVS u = 1) ∧
      (∀ z, σ.a aVS z = 1 → σ'.a aVS z = 1) ∧ σ.v sQT ≤ σ'.v sQT ∧
      ∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k) := by
  have hL := layout_wf n
  set len := (nbrs n edge v).length
  have := runs_forUpA hL sJ sD (scanBody n)
    (fun j σ' acc => acc ≤ 1 + 45 * j ∧ BInv n edge i σ0 σ' ∧ Frame ScanVar BArr σ σ' ∧
      (∀ j' (h : j' < len), j' < j → (netOf n edge σ0 i).inH ((nbrs n edge v)[j']) →
        σ'.a aVS ((nbrs n edge v)[j']) = 1) ∧
      (∀ z, σ.a aVS z = 1 → σ'.a aVS z = 1) ∧ σ.v sQT ≤ σ'.v sQT ∧
      ∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k)
    (fun m' acc => acc ≤ 2 + 45 * len ∧
      ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧
      Frame ScanVar BArr σ σ' ∧
      (∀ u < n, adjN n edge v u → (netOf n edge σ0 i).inH u → σ'.a aVS u = 1) ∧
      (∀ z, σ.a aVS z = 1 → σ'.a aVS z = 1) ∧ σ.v sQT ≤ σ'.v sQT ∧
      ∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k)
    len (writable n sJ (by decide) (by decide)) (nv_lt n sD (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1,
      binv_setV h2 sJ c (by decide) (by decide) (by decide) (by decide), h3.setV _ _ (Or.inl rfl),
      h4, h5, by simpa [Function.update_of_ne (show sQT ≠ sJ by decide)] using h6, h7⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have hO' : OCtx n edge i σ0 v σ' := hO.frame h3 scanVar_sp (by simp [ScanVar, SBVarS])
        (by simp [ScanVar, SBVarS]) h6 h7
      refine (runs_scanBody σ' m' hR' h2 hO' j hj hjv
        (by rw [h3.v sR (by simp [ScanVar, SBVarS])]; exact hr)).mono ?_
      rintro m2 k2 ⟨hk2, σ2, hR2, hB2, hF2, hj2, hV2, hmono2, hqt2, hQ2⟩
      refine ⟨σ2, hR2, hj2, by rw [hF2.v sD (by simp [SBVarS])]; exact hNv, by omega, hB2,
        h3.trans (hF2.mono (fun y hy => Or.inr hy) (fun A h => h)), ?_, fun z hz => hmono2 z (h5 z hz),
        le_trans h6 hqt2, fun k hk => by rw [hQ2 k (lt_of_lt_of_le hk h6), h7 k hk]⟩
      intro j' hj' hj'j hH
      rcases Nat.lt_or_ge j' j with hlt | hge
      · exact hmono2 _ (h4 j' hj' hlt hH)
      · obtain rfl : j' = j := by omega
        exact hV2 hH)
    (fun σ' m' acc hR' _ _ ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨by omega, σ', hR', h2, h3, by
      intro u hu hadj hH
      obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem (mem_nbrs.2 ⟨hu, hadj⟩)
      exact h4 j' hj' hj' hH, h5, h6, h7⟩)
    σ m 0 hR hd ⟨by omega, hB, Frame.refl σ, fun j' _ h => absurd h (by omega), fun z hz => hz,
      le_refl _, fun _ _ => rfl⟩
  exact this.mono (fun m' k h => by simpa using h)

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS8.lean =====
section
/-! # BFS: processing an out-copy (except the sink test) -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

def restStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.geta sT aFV sV ;; .ite (L.cGt sT vZ) (L.addv sY vZ sV ;; pushStmt n) .skip ;;
  L.geta sR aROW sV ;; L.geta sD aDEG sV ;; L.forUpA sJ sD (scanBody n)

def RestVar (x : ℕ) : Prop := x = sR ∨ x = sD ∨ ScanVar x

theorem restVar_sp (x : ℕ) (h : RestVar x) : SpVar x := by
  rcases h with h | h | h
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · exact scanVar_sp x h

theorem runs_rest {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState} {v : ℕ}
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hB : BInv n edge i σ0 σ)
    (hO : OCtx n edge i σ0 v σ) (hFl : Flow.Inv n (netOf n edge σ0 i) (FS σ0)) (hvv : σ.v sV = v) :
    Runs (restStmt n) m (fun m' k => k ≤ 25 + 45 * (nbrs n edge v).length ∧
      ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧ Frame RestVar BArr σ σ' ∧
      (∀ y < 2 * n, Flow.Res (netOf n edge σ0 i) (FS σ0) (v, true) (dec n y) → σ'.a aVS y = 1) ∧
      (∀ z, σ.a aVS z = 1 → σ'.a aVS z = 1) ∧ σ.v sQT ≤ σ'.v sQT ∧
      ∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k) := by
  have hL := layout_wf n
  have hvn := hO.vn
  unfold restStmt
  refine (runs_geta hL hR (writable n sT (by decide) (by decide)) (arr_lt n aFV (by decide))
    (nv_lt n sV (by decide)) (by rw [asize_hi n aFV (by decide) (by decide), hvv]; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have hF1 : Frame RestVar BArr σ σ1 := by
    rw [hσ1]; exact Frame.of_setV _ _ (by simp [RestVar, ScanVar, SBVarS])
  have t1 : σ1.v sT = σ0.a aFV v := by rw [hσ1, upd_eq, hvv, hO.C.fv]
  have hB1 : BInv n edge i σ0 σ1 := by
    rw [hσ1]; exact binv_setV hB sT _ (by decide) (by decide) (by decide) (by decide)
  have hO1 : OCtx n edge i σ0 v σ1 := hO.frame hF1 restVar_sp (by simp [RestVar, ScanVar, SBVarS])
    (by simp [RestVar, ScanVar, SBVarS]) (by rw [hσ1, upd_ne (by decide)]) (fun k _ => by rw [hσ1]; rfl)
  have hite : Runs (.ite ((layout n).cGt sT vZ) ((layout n).addv sY vZ sV ;; pushStmt n) .skip) m1
      (fun m' k => k ≤ 17 ∧ ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧
        Frame RestVar BArr σ σ' ∧ (σ0.a aFV v = 1 → σ'.a aVS v = 1) ∧
        (∀ z, σ.a aVS z = 1 → σ'.a aVS z = 1) ∧ σ.v sQT ≤ σ'.v sQT ∧
        (∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k)) := by
    refine Runs.ite (fun hc => ?_) (fun hc => ?_)
    · rw [cGt_eval hL hR1 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), t1, hO1.C.Z] at hc
      have hfv1 : σ0.a aFV v = 1 := by have := hFl.fv01 v hvn; simp [FS] at this; omega
      refine (runs_addv hL hR1 (writable n sY (by decide) (by decide)) (nv_lt n vZ (by decide))
        (nv_lt n sV (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
      have hF2 : Frame RestVar BArr σ σ2 := by
        rw [hσ2]; exact hF1.setV _ _ (by simp [RestVar, ScanVar, SBVarS])
      have y2 : σ2.v sY = v := by
        rw [hσ2, upd_eq, hO1.C.Z, hσ1, upd_ne (by decide), hvv]; simp
      have hB2 : BInv n edge i σ0 σ2 := by
        rw [hσ2]; exact binv_setV hB1 sY _ (by decide) (by decide) (by decide) (by decide)
      have hO2 : OCtx n edge i σ0 v σ2 := hO.frame hF2 restVar_sp (by simp [RestVar, ScanVar, SBVarS])
        (by simp [RestVar, ScanVar, SBVarS]) (by rw [hσ2, hσ1, upd_ne (by decide), upd_ne (by decide)])
        (fun k _ => by rw [hσ2, hσ1]; rfl)
      refine (runs_pushStep σ2 m2 hR2 hB2 hO2.C.Z hO2.qh hO2.hX (by rw [y2]; omega) ?_ ?_).mono ?_
      · rw [hO2.x, y2, dec_ge, dec_lt hvn]; exact Or.inr ⟨rfl, by simpa [FS] using hfv1⟩
      · rw [y2, dec_lt hvn]; exact hO.vH
      · rintro m3 k3 ⟨hk3, σ3, hR3, hB3, hF3, hV3, hmono3, hqt3, hQ3⟩
        have ha2 : σ2.a = σ.a := by rw [hσ2, hσ1]; rfl
        have hqt2 : σ2.v sQT = σ.v sQT := by rw [hσ2, hσ1, upd_ne (by decide), upd_ne (by decide)]
        refine ⟨by omega, σ3, hR3, hB3, hF2.trans (hF3.mono (fun y hy => by
          rcases hy with h | h | h <;> simp [RestVar, ScanVar, SBVarS, h]) (fun A h => h)),
          fun _ => by rw [← y2]; exact hV3, fun z hz => hmono3 z (by rw [ha2]; exact hz),
          by rw [← hqt2]; exact hqt3, fun k hk => by rw [hQ3 k (by rw [hqt2]; exact hk), ha2]⟩
    · rw [cGt_eval hL hR1 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), t1, hO1.C.Z] at hc
      refine Runs.skip ⟨by omega, σ1, hR1, hB1, hF1, fun h => by omega, fun z hz => by rw [hσ1]; exact hz,
        by rw [hσ1, upd_ne (by decide)], fun k _ => by rw [hσ1]; rfl⟩
  refine hite.then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hB2, hF2, hV2, hmono2, hqt2, hQ2⟩
  have hO2 : OCtx n edge i σ0 v σ2 := hO.frame hF2 restVar_sp (by simp [RestVar, ScanVar, SBVarS])
    (by simp [RestVar, ScanVar, SBVarS]) hqt2 hQ2
  have v2 : σ2.v sV = v := by rw [hF2.v sV (by simp [RestVar, ScanVar, SBVarS])]; exact hvv
  refine (runs_geta hL hR2 (writable n sR (by decide) (by decide)) (arr_lt n aROW (by decide))
    (nv_lt n sV (by decide)) (by rw [asize_ROW, v2]; exact hvn)).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
  refine (runs_geta hL hR3 (writable n sD (by decide) (by decide)) (arr_lt n aDEG (by decide))
    (nv_lt n sV (by decide)) (by rw [asize_DEG, hσ3, upd_ne (by decide), v2]; exact hvn)).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
  have hF4 : Frame RestVar BArr σ σ4 := by
    rw [hσ4, hσ3]; exact (hF2.setV _ _ (Or.inl rfl)).setV _ _ (Or.inr (Or.inl rfl))
  have hF24 : Frame RestVar BArr σ2 σ4 := by
    rw [hσ4, hσ3]; exact (Frame.of_setV _ _ (Or.inl rfl)).setV _ _ (Or.inr (Or.inl rfl))
  have hB4 : BInv n edge i σ0 σ4 := by
    rw [hσ4, hσ3]
    exact binv_setV (binv_setV hB2 sR _ (by decide) (by decide) (by decide) (by decide)) sD _
      (by decide) (by decide) (by decide) (by decide)
  have hO4 : OCtx n edge i σ0 v σ4 := hO2.frame hF24 restVar_sp (by simp [RestVar, ScanVar, SBVarS])
    (by simp [RestVar, ScanVar, SBVarS]) (by rw [hσ4, hσ3, upd_ne (by decide), upd_ne (by decide)])
    (fun k _ => by rw [hσ4, hσ3]; rfl)
  have r4 : σ4.v sR = v * n := by
    rw [hσ4, upd_ne (by decide), hσ3, upd_eq, v2, hO2.C.row, (hO.rows v hvn).row]
  have d4 : σ4.v sD = (nbrs n edge v).length := by
    rw [hσ4, upd_eq, hσ3, AState.setV_a, upd_ne (by decide), v2, hO2.C.deg, (hO.rows v hvn).deg]
  have ha4 : σ4.a = σ2.a := by rw [hσ4, hσ3]; rfl
  have hqt4 : σ4.v sQT = σ2.v sQT := by rw [hσ4, hσ3, upd_ne (by decide), upd_ne (by decide)]
  refine (runs_nbScan σ4 m4 hR4 hB4 hO4 r4 d4).mono ?_
  rintro m5 k5 ⟨hk5, σ5, hR5, hB5, hF5, hV5, hmono5, hqt5, hQ5⟩
  refine ⟨by omega, σ5, hR5, hB5, hF4.trans (hF5.mono (fun y hy => Or.inr (Or.inr hy)) (fun A h => h)),
    ?_, fun z hz => hmono5 z (by rw [ha4]; exact hmono2 z hz), le_trans hqt2 (by rw [← hqt4]; exact hqt5),
    fun k hk => by rw [hQ5 k (by rw [hqt4]; exact lt_of_lt_of_le hk hqt2), ha4, hQ2 k hk]⟩
  intro y hy hres
  rcases Nat.lt_or_ge y n with hyn | hyn
  · rw [dec_lt hyn] at hres
    rcases hres with ⟨hadj, -, hyH⟩ | ⟨rfl, hf⟩
    · exact hV5 y hyn hadj hyH
    · exact hmono5 _ (by rw [ha4]; exact hV2 (by simpa [FS] using hf))
  · obtain ⟨u, rfl⟩ : ∃ u, y = n + u := ⟨y - n, by omega⟩
    rw [dec_ge] at hres; exact absurd hres (by simp [Flow.Res])

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS9.lean =====
section
/-! # BFS: processing an out-copy, with the sink test -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

/-- `sB := [LAB[sV] = 2]`. -/
def pbStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.setv sB 0 ;; L.geta sT aLAB sV ;;
  .ite (L.cGt sT vONE) (L.decv sT ;; L.decv sT ;; .ite (L.cLe sT vZ) (L.setv sB 1) .skip) .skip

def PbVar (x : ℕ) : Prop := x = sT ∨ x = sB

theorem runs_pb {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hONE : σ.v vONE = 1) (hv : σ.v sV < n) :
    Runs (pbStmt n) m (fun m' k => k ≤ 12 ∧ ∃ σ', Rel (layout n) σ' m' ∧ Frame PbVar NoArr σ σ' ∧
      (0 < σ'.v sB ↔ σ.a aLAB (σ.v sV) = 2)) := by
  have hL := layout_wf n
  unfold pbStmt
  have nT : ¬ PbVar vZ := by unfold PbVar; decide
  have nO : ¬ PbVar vONE := by unfold PbVar; decide
  have nV : ¬ PbVar sV := by unfold PbVar; decide
  refine (runs_setv hL hR (writable n sB (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have hF1 : Frame PbVar NoArr σ σ1 := by rw [hσ1]; exact Frame.of_setV _ _ (Or.inr rfl)
  have c1 : σ1.v sB = 0 := by rw [hσ1]; simp
  refine (runs_geta hL hR1 (writable n sT (by decide) (by decide)) (arr_lt n aLAB (by decide))
    (nv_lt n sV (by decide))
    (by rw [asize_hi n aLAB (by decide) (by decide), hF1.v sV nV]; omega)).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have hF2 : Frame PbVar NoArr σ σ2 := by rw [hσ2]; exact hF1.setV _ _ (Or.inl rfl)
  have t2 : σ2.v sT = σ.a aLAB (σ.v sV) := by
    rw [hσ2, upd_eq, hF1.a aLAB id, hF1.v sV nV]
  have c2 : σ2.v sB = 0 := by rw [hσ2, upd_ne (by decide), c1]
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR2 (nv_lt n sT (by decide)) (nv_lt n vONE (by decide)), t2, hF2.v vONE nO,
      hONE] at hc
    refine (runs_decv hL hR2 (writable n sT (by decide) (by decide))).then ?_
    rintro m3 _ ⟨rfl, hR3⟩
    refine (runs_decv hL hR3 (writable n sT (by decide) (by decide))).then ?_
    rintro m4 _ ⟨rfl, hR4⟩
    obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
    have hF4 : Frame PbVar NoArr σ σ4 := by
      rw [hσ4]; exact (hF2.setV _ _ (Or.inl rfl)).setV _ _ (Or.inl rfl)
    have t4 : σ4.v sT = σ.a aLAB (σ.v sV) - 1 - 1 := by
      rw [hσ4, upd_eq, upd_eq, t2]
    have c4 : σ4.v sB = 0 := by rw [hσ4, upd_ne (by decide), upd_ne (by decide), c2]
    refine Runs.ite (fun hc' => ?_) (fun hc' => ?_)
    · rw [cLe_eval hL hR4 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), t4, hF4.v vZ nT,
        hZ] at hc'
      refine (runs_setv hL hR4 (writable n sB (by decide) (by decide)) 1).mono ?_
      rintro m5 k ⟨rfl, hR5⟩
      refine ⟨by omega, _, hR5, hF4.setV _ _ (Or.inr rfl), ?_⟩
      rw [upd_eq]; constructor <;> intro <;> omega
    · rw [cLe_eval hL hR4 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), t4, hF4.v vZ nT,
        hZ] at hc'
      refine Runs.skip ⟨by omega, σ4, hR4, hF4, ?_⟩
      rw [c4]; constructor <;> intro h <;> omega
  · rw [cGt_eval hL hR2 (nv_lt n sT (by decide)) (nv_lt n vONE (by decide)), t2, hF2.v vONE nO,
      hONE] at hc
    refine Runs.skip ⟨by omega, σ2, hR2, hF2, ?_⟩
    rw [c2]; constructor <;> intro h <;> omega

theorem binv_reach {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ σ' : AState}
    (hB : BInv n edge i σ0 σ) (ha : σ'.a = σ.a) (h1 : σ'.v sQT = σ.v sQT) (h2 : σ'.v sQH = σ.v sQH)
    (h3 : σ'.v sRCH = 1) (hE : σ'.v sE < n) (hpb : (netOf n edge σ0 i).pb (σ'.v sE))
    (hvs : σ.a aVS (n + σ'.v sE) = 1) : BInv n edge i σ0 σ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, -, -, -, -⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by omega, fun h => by omega, by omega,
    fun _ => ⟨hE, hpb, by rw [ha]; exact hvs⟩⟩ <;> simp only [ha, h1, h2] <;> assumption

def outBody (n : ℕ) : Stmt :=
  let L := layout n
  L.subv sV sX vN ;; pbStmt n ;;
  .ite (L.cGt sB vZ) (L.setv sRCH 1 ;; L.addv sE vZ sV) (restStmt n)

def OutVar (x : ℕ) : Prop := x = sV ∨ x = sB ∨ x = sRCH ∨ x = sE ∨ RestVar x

theorem outVar_sp (x : ℕ) (h : OutVar x) : SpVar x := by
  rcases h with h | h | h | h | h
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · exact restVar_sp x h

theorem runs_outBody {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState} {v : ℕ}
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hB : BInv n edge i σ0 σ)
    (hO : OCtx n edge i σ0 v σ) (hFl : Flow.Inv n (netOf n edge σ0 i) (FS σ0)) :
    Runs (outBody n) m (fun m' k => k ≤ 40 + 45 * (nbrs n edge v).length ∧
      ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧ Frame OutVar BArr σ σ' ∧
      (σ'.v sRCH = 0 → ¬ (netOf n edge σ0 i).pb v ∧
        ∀ y < 2 * n, Flow.Res (netOf n edge σ0 i) (FS σ0) (v, true) (dec n y) → σ'.a aVS y = 1) ∧
      (∀ z, σ.a aVS z = 1 → σ'.a aVS z = 1) ∧ σ.v sQT ≤ σ'.v sQT ∧
      ∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k) := by
  have hL := layout_wf n
  have hvn := hO.vn
  unfold outBody
  refine (runs_subv hL hR (writable n sV (by decide) (by decide)) (nv_lt n sX (by decide))
    (nv_lt n vN (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have hF1 : Frame OutVar BArr σ σ1 := by rw [hσ1]; exact Frame.of_setV _ _ (Or.inl rfl)
  have v1 : σ1.v sV = v := by rw [hσ1, upd_eq, hO.x, hO.C.N]; omega
  have hB1 : BInv n edge i σ0 σ1 := by
    rw [hσ1]; exact binv_setV hB sV _ (by decide) (by decide) (by decide) (by decide)
  have hO1 : OCtx n edge i σ0 v σ1 := hO.frame hF1 outVar_sp (by simp [OutVar, RestVar, ScanVar, SBVarS])
    (by simp [OutVar, RestVar, ScanVar, SBVarS]) (by rw [hσ1, upd_ne (by decide)])
    (fun k _ => by rw [hσ1]; rfl)
  refine (runs_pb σ1 m1 hR1 hO1.C.Z hO1.C.ONE (by rw [v1]; exact hvn)).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hF2', hc2⟩
  have e2a : σ2.a = σ1.a := funext fun A => hF2'.a A id
  have e2 : ∀ y, ¬ PbVar y → σ2.v y = σ1.v y := hF2'.v
  have hF2 : Frame OutVar BArr σ σ2 := hF1.trans (hF2'.mono (fun y hy => by
    rcases hy with h | h <;> simp [OutVar, RestVar, ScanVar, SBVarS, h]) (fun A h => h.elim))
  have hB2 : BInv n edge i σ0 σ2 := binv_congr hB1 e2a (e2 _ (by unfold PbVar; decide))
    (e2 _ (by unfold PbVar; decide)) (e2 _ (by unfold PbVar; decide)) (e2 _ (by unfold PbVar; decide))
  have hO2 : OCtx n edge i σ0 v σ2 := hO1.frame (hF2'.mono (fun y h => h) (fun A h => h.elim))
    (fun y hy => by rcases hy with h | h <;> subst h <;> unfold SpVar <;> decide)
    (by unfold PbVar; decide) (by unfold PbVar; decide) (by rw [e2 _ (by unfold PbVar; decide)])
    (fun k _ => by rw [e2a])
  have v2 : σ2.v sV = v := by rw [e2 _ (by unfold PbVar; decide), v1]
  have hpbiff : 0 < σ2.v sB ↔ (netOf n edge σ0 i).pb v := by
    rw [hc2, v1, hσ1, AState.setV_a, hO.C.lab]; rfl
  have ha2 : σ2.a = σ.a := by rw [e2a, hσ1]; rfl
  have hqt2 : σ2.v sQT = σ.v sQT := by rw [e2 _ (by unfold PbVar; decide), hσ1, upd_ne (by decide)]
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR2 (nv_lt n sB (by decide)) (nv_lt n vZ (by decide)), hO2.C.Z] at hc
    refine (runs_setv hL hR2 (writable n sRCH (by decide) (by decide)) 1).then ?_
    rintro m3 _ ⟨rfl, hR3⟩
    refine (runs_addv hL hR3 (writable n sE (by decide) (by decide)) (nv_lt n vZ (by decide))
      (nv_lt n sV (by decide))).mono ?_
    rintro m4 _ ⟨rfl, hR4⟩
    obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
    have hE4 : σ4.v sE = v := by
      rw [hσ4, upd_eq, upd_ne (by decide), upd_ne (by decide), hO2.C.Z, v2]; simp
    have hvs : σ2.a aVS (n + v) = 1 := by
      rw [← hO2.x, hO2.hX, hB2.vs _ (hB2.qlt _ hO2.qh), if_pos ⟨_, hO2.qh, rfl⟩]
    refine ⟨by omega, σ4, hR4, ?_, ?_, fun h => ?_, fun z hz => ?_, ?_, fun k _ => ?_⟩
    · refine binv_reach hB2 (by rw [hσ4]; rfl) (by rw [hσ4, upd_ne (by decide), upd_ne (by decide)])
        (by rw [hσ4, upd_ne (by decide), upd_ne (by decide)]) (by rw [hσ4, upd_ne (by decide), upd_eq])
        (by rw [hE4]; exact hvn) (by rw [hE4]; exact hpbiff.1 hc) (by rw [hE4]; exact hvs)
    · rw [hσ4]; exact (hF2.setV _ _ (by simp [OutVar])).setV _ _ (by simp [OutVar])
    · rw [hσ4, upd_ne (by decide), upd_eq] at h; exact absurd h one_ne_zero
    · rw [hσ4]; simp only [AState.setV_a]; rw [ha2]; exact hz
    · rw [hσ4, upd_ne (by decide), upd_ne (by decide), hqt2]
    · rw [hσ4]; simp only [AState.setV_a]; rw [ha2]
  · rw [cGt_eval hL hR2 (nv_lt n sB (by decide)) (nv_lt n vZ (by decide)), hO2.C.Z] at hc
    have hnpb : ¬ (netOf n edge σ0 i).pb v := fun h => hc (hpbiff.2 h)
    refine (runs_rest σ2 m2 hR2 hB2 hO2 hFl v2).mono ?_
    rintro m3 k3 ⟨hk3, σ3, hR3, hB3, hF3, hV3, hmono3, hqt3, hQ3⟩
    refine ⟨by omega, σ3, hR3, hB3, hF2.trans (hF3.mono (fun y hy => Or.inr (Or.inr (Or.inr (Or.inr hy))))
      (fun A h => h)), fun _ => ⟨hnpb, hV3⟩, fun z hz => hmono3 z (by rw [ha2]; exact hz),
      by rw [← hqt2]; exact hqt3, fun k hk => by rw [hQ3 k (by rw [hqt2]; exact hk), ha2]⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS10.lean =====
section
/-! # BFS: one loop step -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

/-- Advancing the queue head over a processed node. -/
theorem binv_incqh {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState}
    (hB : BInv n edge i σ0 σ) (hqh : σ.v sQH < σ.v sQT)
    (hcl : σ.v sRCH = 0 → ∀ y < 2 * n, Flow.Res (netOf n edge σ0 i) (FS σ0)
      (dec n (σ.a aQ (σ.v sQH))) (dec n y) → σ.a aVS y = 1)
    (hpb : σ.v sRCH = 0 → n ≤ σ.a aQ (σ.v sQH) → ¬ (netOf n edge σ0 i).pb (σ.a aQ (σ.v sQH) - n)) :
    BInv n edge i σ0 (σ.setV sQH (σ.v sQH + 1)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hB
  have eT : (σ.setV sQH (σ.v sQH + 1)).v sQT = σ.v sQT := upd_ne (by decide)
  have eR : (σ.setV sQH (σ.v sQH + 1)).v sRCH = σ.v sRCH := upd_ne (by decide)
  have eE : (σ.setV sQH (σ.v sQH + 1)).v sE = σ.v sE := upd_ne (by decide)
  have eH : (σ.setV sQH (σ.v sQH + 1)).v sQH = σ.v sQH + 1 := upd_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [eT, eR, eE, eH, AState.setV_a]
  · exact a1
  · omega
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7
  · exact a8
  · intro h k hk y hy hres
    rcases Nat.lt_or_ge k (σ.v sQH) with hlt | hge
    · exact a9 h k hlt y hy hres
    · obtain rfl : k = σ.v sQH := by omega
      exact hcl h y hy hres
  · intro h k hk hn
    rcases Nat.lt_or_ge k (σ.v sQH) with hlt | hge
    · exact a10 h k hlt hn
    · obtain rfl : k = σ.v sQH := by omega
      exact hpb h hn
  · exact a11
  · exact a12

def goStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.setv sM 0 ;; .ite (L.cGt sQT sQH) (.ite (L.cLe sRCH vZ) (L.setv sM 1) .skip) .skip

theorem runs_go {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0) :
    Runs (goStmt n) m (fun m' k => k ≤ 6 ∧ ∃ c, Rel (layout n) (σ.setV sM c) m' ∧
      (0 < c ↔ σ.v sQH < σ.v sQT ∧ σ.v sRCH = 0)) := by
  have hL := layout_wf n
  unfold goStmt
  refine (runs_setv hL hR (writable n sM (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  have e : ∀ y, y ≠ sM → (σ.setV sM 0).v y = σ.v y := fun y hy => upd_ne hy
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR1 (nv_lt n sQT (by decide)) (nv_lt n sQH (by decide)), e _ (by decide),
      e _ (by decide)] at hc
    refine Runs.ite (fun hc' => ?_) (fun hc' => ?_)
    · rw [cLe_eval hL hR1 (nv_lt n sRCH (by decide)) (nv_lt n vZ (by decide)), e _ (by decide),
        e _ (by decide), hZ] at hc'
      refine (runs_setv hL hR1 (writable n sM (by decide) (by decide)) 1).mono ?_
      rintro m2 k ⟨rfl, hR2⟩
      refine ⟨by omega, 1, ?_, ⟨fun _ => ⟨hc, by omega⟩, fun _ => by omega⟩⟩
      have : (σ.setV sM 0).setV sM 1 = σ.setV sM 1 := by
        simp only [AState.setV, Function.update_idem]
      rw [← this]; exact hR2
    · rw [cLe_eval hL hR1 (nv_lt n sRCH (by decide)) (nv_lt n vZ (by decide)), e _ (by decide),
        e _ (by decide), hZ] at hc'
      exact Runs.skip ⟨by omega, 0, hR1, ⟨fun h => by omega, fun h => by omega⟩⟩
  · rw [cGt_eval hL hR1 (nv_lt n sQT (by decide)) (nv_lt n sQH (by decide)), e _ (by decide),
      e _ (by decide)] at hc
    exact Runs.skip ⟨by omega, 0, hR1, ⟨fun h => by omega, fun h => by omega⟩⟩

/-- Cost weight of a queue entry: out-copies pay for their adjacency list. -/
def cdeg (n : ℕ) (edge : Fin n → Fin n → Bool) (x : ℕ) : ℕ :=
  if n ≤ x then (nbrs n edge (x - n)).length else 0

def bfsStep (n : ℕ) : Stmt :=
  let L := layout n
  L.geta sX aQ sQH ;; .ite (L.cGt vN sX) (inBody n) (outBody n) ;; L.incv sQH ;; goStmt n

def StepVar (x : ℕ) : Prop := x = sX ∨ x = sQH ∨ x = sM ∨ InVar x ∨ OutVar x

theorem stepVar_sp (x : ℕ) (h : StepVar x) : SpVar x := by
  rcases h with h | h | h | h | h
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · rcases h with h | h | h | h <;> subst h <;> unfold SpVar <;> decide
  · exact outVar_sp x h

/-- Fixed data of one BFS run. -/
structure GCtx (n : ℕ) (edge : Fin n → Fin n → Bool) (i : ℕ) (σ0 : AState) : Prop where
  rows : ∀ u < n, RowOK n edge σ0 u
  ni : σ0.v vNI = i
  fl : Flow.Inv n (netOf n edge σ0 i) (FS σ0)

theorem runs_bfsStep {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState}
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hB : BInv n edge i σ0 σ) (hC : BCtx n σ0 σ)
    (hG : GCtx n edge i σ0) (hqh : σ.v sQH < σ.v sQT) (hR0 : σ.v sRCH = 0) :
    Runs (bfsStep n) m (fun m' k => k ≤ 80 + 45 * cdeg n edge (σ.a aQ (σ.v sQH)) ∧
      ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧ Frame StepVar BArr σ σ' ∧
      σ'.v sQH = σ.v sQH + 1 ∧ σ.v sQT ≤ σ'.v sQT ∧
      (∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k) ∧
      (0 < σ'.v sM ↔ σ'.v sQH < σ'.v sQT ∧ σ'.v sRCH = 0)) := by
  have hL := layout_wf n
  unfold bfsStep
  have hxlt := hB.qlt _ hqh
  have hqt0 := hB.qt
  set x := σ.a aQ (σ.v sQH) with hx
  refine (runs_geta hL hR (writable n sX (by decide) (by decide)) (arr_lt n aQ (by decide))
    (nv_lt n sQH (by decide)) (by rw [asize_hi n aQ (by decide) (by decide)]; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have hF1 : Frame StepVar BArr σ σ1 := by rw [hσ1]; exact Frame.of_setV _ _ (Or.inl rfl)
  have hB1 : BInv n edge i σ0 σ1 := by
    rw [hσ1]; exact binv_setV hB sX _ (by decide) (by decide) (by decide) (by decide)
  have hC1 : BCtx n σ0 σ1 := hC.frame hF1 stepVar_sp (fun A h => h)
  have x1 : σ1.v sX = x := by rw [hσ1, upd_eq]
  have qh1 : σ1.v sQH = σ.v sQH := by rw [hσ1, upd_ne (by decide)]
  have qt1 : σ1.v sQT = σ.v sQT := by rw [hσ1, upd_ne (by decide)]
  have rc1 : σ1.v sRCH = σ.v sRCH := by rw [hσ1, upd_ne (by decide)]
  have a1 : σ1.a = σ.a := by rw [hσ1]; rfl
  have hX1 : σ1.v sX = σ1.a aQ (σ1.v sQH) := by rw [x1, qh1, a1]
  have hqh1 : σ1.v sQH < σ1.v sQT := by rw [qh1, qt1]; exact hqh
  have hvH : (netOf n edge σ0 i).inH (dec n x).1 := hB.vH _ hqh
  -- the processing of `x`
  have hite : Runs (.ite ((layout n).cGt vN sX) (inBody n) (outBody n)) m1
      (fun m' k => k ≤ 62 + 45 * cdeg n edge x ∧ ∃ σ', Rel (layout n) σ' m' ∧
        BInv n edge i σ0 σ' ∧ Frame StepVar BArr σ σ' ∧ σ'.v sQH = σ.v sQH ∧
        σ.v sQT ≤ σ'.v sQT ∧ (∀ k < σ.v sQT, σ'.a aQ k = σ.a aQ k) ∧
        (σ'.v sRCH = 0 → (∀ y < 2 * n, Flow.Res (netOf n edge σ0 i) (FS σ0) (dec n x) (dec n y) →
          σ'.a aVS y = 1) ∧ (n ≤ x → ¬ (netOf n edge σ0 i).pb (x - n)))) := by
    refine Runs.ite (fun hc => ?_) (fun hc => ?_)
    · rw [cGt_eval hL hR1 (nv_lt n vN (by decide)) (nv_lt n sX (by decide)), x1, hC1.N] at hc
      refine (runs_inBody σ1 m1 hR1 hB1 hC1 hG.fl hqh1 hX1 (by rw [x1]; exact hc)).mono ?_
      rintro m2 k2 ⟨hk2, σ2, hR2, hB2, hF2, hqt2, hQ2, hcl2⟩
      refine ⟨by omega, σ2, hR2, hB2, hF1.trans (hF2.mono (fun y hy => Or.inr (Or.inr (Or.inr (Or.inl hy))))
        (fun A h => h)), by rw [hF2.v sQH (by simp [InVar]), qh1], by rw [← qt1]; exact hqt2,
        fun k hk => by rw [hQ2 k (by rw [qt1]; exact hk), a1], fun _ => ⟨?_, fun h => by omega⟩⟩
      intro y hy hres; rw [x1] at hcl2; exact hcl2 y hy hres
    · rw [cGt_eval hL hR1 (nv_lt n vN (by decide)) (nv_lt n sX (by decide)), x1, hC1.N] at hc
      have hxn : n ≤ x := by omega
      have hO1 : OCtx n edge i σ0 (x - n) σ1 := ⟨hC1, hG.rows, hG.ni, by omega, by rw [x1]; omega,
        by rw [dec, if_neg (by omega)] at hvH; exact hvH, hqh1, hX1⟩
      refine (runs_outBody σ1 m1 hR1 hB1 hO1 hG.fl).mono ?_
      rintro m2 k2 ⟨hk2, σ2, hR2, hB2, hF2, hcl2, hmono2, hqt2, hQ2⟩
      have hcd : cdeg n edge x = (nbrs n edge (x - n)).length := by simp [cdeg, hxn]
      refine ⟨by rw [hcd]; omega, σ2, hR2, hB2, hF1.trans (hF2.mono (fun y hy => Or.inr (Or.inr (Or.inr
        (Or.inr hy)))) (fun A h => h)), by rw [hF2.v sQH (by simp [OutVar, RestVar, ScanVar, SBVarS]), qh1],
        by rw [← qt1]; exact hqt2, fun k hk => by rw [hQ2 k (by rw [qt1]; exact hk), a1],
        fun h => ⟨fun y hy hres => ?_, fun _ => (hcl2 h).1⟩⟩
      have : dec n x = (x - n, true) := by simp [dec, show ¬ x < n by omega]
      rw [this] at hres
      exact (hcl2 h).2 y hy hres
  refine hite.then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hB2, hF2, qh2, hqt2, hQ2, hcl2⟩
  refine (runs_incv hL hR2 (writable n sQH (by decide) (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  have hqh2 : σ2.v sQH < σ2.v sQT := by omega
  have hx2 : σ2.a aQ (σ2.v sQH) = x := by rw [qh2, hQ2 _ hqh]
  have hB3 : BInv n edge i σ0 (σ2.setV sQH (σ2.v sQH + 1)) :=
    binv_incqh hB2 hqh2 (fun h => by rw [hx2]; exact (hcl2 h).1)
      (fun h hn => by rw [hx2] at hn ⊢; exact (hcl2 h).2 hn)
  refine (runs_go _ m3 hR3 (by rw [upd_ne (by decide), hF2.v vZ (by simp [StepVar, InVar, OutVar,
    RestVar, ScanVar, SBVarS])]; exact hC.Z)).mono ?_
  rintro m4 k4 ⟨hk4, c, hR4, hc⟩
  refine ⟨by omega, _, hR4, binv_setV hB3 sM c (by decide) (by decide) (by decide) (by decide),
    (hF2.setV _ _ (Or.inr (Or.inl rfl))).setV _ _ (Or.inr (Or.inr (Or.inl rfl))), ?_, ?_, ?_, ?_⟩
  · rw [upd_ne (by decide), upd_eq, qh2]
  · rw [upd_ne (by decide), upd_ne (by decide)]; exact hqt2
  · intro k hk; simp only [AState.setV_a]; exact hQ2 k hk
  · rw [upd_eq, upd_ne (show sQH ≠ sM by decide), upd_ne (show sQT ≠ sM by decide),
      upd_ne (show sRCH ≠ sM by decide)]; exact hc

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS11.lean =====
section
/-! # BFS: the main loop -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

def Dsum (n : ℕ) (edge : Fin n → Fin n → Bool) : ℕ := ∑ v ∈ Finset.range n, (nbrs n edge v).length

theorem sum_cdeg_le {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState}
    (hB : BInv n edge i σ0 σ) {q : ℕ} (hq : q ≤ σ.v sQT) :
    ∑ k ∈ Finset.range q, cdeg n edge (σ.a aQ k) ≤ Dsum n edge := by
  rw [← Finset.sum_image (f := cdeg n edge) (g := σ.a aQ) (s := Finset.range q) (by
    intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact hB.qinj a (by omega) b (by omega) h)]
  calc ∑ x ∈ (Finset.range q).image (σ.a aQ), cdeg n edge x
      ≤ ∑ x ∈ Finset.range (n + n), cdeg n edge x := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hx
        rw [Finset.mem_range] at hk ⊢
        have := hB.qlt k (by omega); omega
    _ = Dsum n edge := by
        rw [Finset.sum_range_add, Dsum]
        have h1 : ∑ x ∈ Finset.range n, cdeg n edge x = 0 :=
          Finset.sum_eq_zero (fun x hx => by
            rw [Finset.mem_range] at hx; simp [cdeg, show ¬ n ≤ x by omega])
        rw [h1, zero_add]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp [cdeg]

def bfsLoop (n : ℕ) : Stmt := goStmt n ;; .loop ((layout n).cGt sM vZ) (bfsStep n)

theorem runs_bfsLoop {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState}
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hB : BInv n edge i σ0 σ) (hC : BCtx n σ0 σ)
    (hG : GCtx n edge i σ0) (hqh0 : σ.v sQH = 0) :
    Runs (bfsLoop n) m (fun m' k => k ≤ 8 + 82 * (2 * n) + 45 * Dsum n edge ∧
      ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧ Frame StepVar BArr σ σ' ∧
      (σ'.v sRCH = 0 → σ'.v sQH = σ'.v sQT)) := by
  have hL := layout_wf n
  unfold bfsLoop
  refine (runs_go σ m hR hC.Z).then ?_
  rintro m1 k1 ⟨hk1, c, hR1, hc⟩
  set I : Mem → ℕ → ℕ → Prop := fun m' acc v => ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧
    Frame StepVar BArr σ σ' ∧ (0 < σ'.v sM ↔ σ'.v sQH < σ'.v sQT ∧ σ'.v sRCH = 0) ∧
    v = 2 * n - σ'.v sQH ∧
    acc ≤ k1 + 82 * σ'.v sQH + 45 * ∑ k ∈ Finset.range (σ'.v sQH), cdeg n edge (σ'.a aQ k)
  have hloop := Runs.loop' (c := (layout n).cGt sM vZ) (b := bfsStep n) I
    (Q := fun m' k => k ≤ k1 + 1 + 82 * (2 * n) + 45 * Dsum n edge ∧
      ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧ Frame StepVar BArr σ σ' ∧
      (σ'.v sRCH = 0 → σ'.v sQH = σ'.v sQT))
    (by
      rintro m' acc v ⟨σ', hR', hB', hF', hM', rfl, hacc⟩ hcond
      have hC' : BCtx n σ0 σ' := hC.frame hF' stepVar_sp (fun A h => h)
      rw [cGt_eval hL hR' (nv_lt n sM (by decide)) (nv_lt n vZ (by decide)), hC'.Z] at hcond
      obtain ⟨hqh', hr0'⟩ := hM'.1 hcond
      have hqt' := hB'.qt
      refine (runs_bfsStep σ' m' hR' hB' hC' hG hqh' hr0').mono ?_
      rintro m2 k2 ⟨hk2, σ2, hR2, hB2, hF2, hqh2, hqt2, hQ2, hM2⟩
      refine ⟨2 * n - σ2.v sQH, by omega, σ2, hR2, hB2, hF'.trans hF2, hM2, rfl, ?_⟩
      rw [hqh2, Finset.sum_range_succ]
      have : ∑ k ∈ Finset.range (σ'.v sQH), cdeg n edge (σ2.a aQ k) =
          ∑ k ∈ Finset.range (σ'.v sQH), cdeg n edge (σ'.a aQ k) :=
        Finset.sum_congr rfl (fun k hk => by rw [hQ2 k (by rw [Finset.mem_range] at hk; omega)])
      rw [this, hQ2 _ hqh']
      nlinarith)
    (by
      rintro m' acc v ⟨σ', hR', hB', hF', hM', rfl, hacc⟩ hcond
      have hC' : BCtx n σ0 σ' := hC.frame hF' stepVar_sp (fun A h => h)
      rw [cGt_eval hL hR' (nv_lt n sM (by decide)) (nv_lt n vZ (by decide)), hC'.Z] at hcond
      have hqt' := hB'.qt
      have hqq := hB'.qh
      have hs := sum_cdeg_le hB' hqq
      refine ⟨by
        generalize ∑ k ∈ Finset.range (σ'.v sQH), cdeg n edge (σ'.a aQ k) = S at hs hacc
        omega, σ', hR', hB', hF', fun h => ?_⟩
      by_contra hne
      exact hcond (hM'.2 ⟨lt_of_le_of_ne hB'.qh hne, h⟩))
  refine (hloop _ m1 k1 ⟨σ.setV sM c, hR1, binv_setV hB sM c (by decide) (by decide) (by decide)
    (by decide), Frame.of_setV _ _ (Or.inr (Or.inr (Or.inl rfl))), ?_, rfl, ?_⟩).mono ?_
  · rw [upd_eq, upd_ne (by decide), upd_ne (by decide), upd_ne (by decide)]; exact hc
  · rw [upd_ne (by decide), hqh0]; simp
  · rintro m' k ⟨hk, σ', hR', hB', hF', hfin⟩
    exact ⟨by omega, σ', hR', hB', hF', hfin⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS12.lean =====
section
/-! # BFS: initialisation (clear the visited marks, enqueue the sources) -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

def srcBody (n : ℕ) : Stmt :=
  let L := layout n
  L.geta sT aLAB sI ;;
  .ite (L.cGt sT vZ) (.ite (L.cLe sT vONE)
    (L.seta aVS sI vONE ;; L.seta aPAR sI vZ ;; L.seta aQ sQT sI ;; L.incv sQT) .skip) .skip

def InitVar (x : ℕ) : Prop := x = sN2 ∨ x = sI ∨ x = sQH ∨ x = sQT ∨ x = sRCH ∨ x = sT

theorem initVar_sp (x : ℕ) (h : InitVar x) : SpVar x := by
  rcases h with h | h | h | h | h | h <;> subst h <;> unfold SpVar <;> decide

/-- Invariant of the source loop after vertices `< j`. -/
structure SInv (n : ℕ) (σ0 σs σ : AState) (j : ℕ) : Prop where
  qt : σ.v sQT ≤ j
  qh : σ.v sQH = 0
  rch : σ.v sRCH = 0
  q : ∀ k < σ.v sQT, σ.a aQ k < j ∧ σ0.a aLAB (σ.a aQ k) = 1 ∧ σ.a aPAR (σ.a aQ k) = 0
  mono : ∀ k k', k < k' → k' < σ.v sQT → σ.a aQ k < σ.a aQ k'
  vs : ∀ x < 2 * n, σ.a aVS x = if x < j ∧ σ0.a aLAB x = 1 then 1 else 0
  cov : ∀ v < j, σ0.a aLAB v = 1 → ∃ k < σ.v sQT, σ.a aQ k = v
  fr : Frame InitVar BArr σs σ

theorem runs_srcBody {n : ℕ} {σ0 σs : AState} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m)
    (hC : BCtx n σ0 σs) (j : ℕ) (hj : j < n) (hjv : σ.v sI = j) (hS : SInv n σ0 σs σ j) :
    Runs (srcBody n) m (fun m' k => k ≤ 16 ∧ ∃ σ', Rel (layout n) σ' m' ∧ σ'.v sI = j ∧
      σ'.v vN = σ.v vN ∧ SInv n σ0 σs σ' (j + 1)) := by
  have hL := layout_wf n
  unfold srcBody
  have hC' : BCtx n σ0 σ := hC.frame hS.fr initVar_sp (fun A h => h)
  refine (runs_geta hL hR (writable n sT (by decide) (by decide)) (arr_lt n aLAB (by decide))
    (nv_lt n sI (by decide)) (by rw [asize_hi n aLAB (by decide) (by decide), hjv]; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have t1 : σ1.v sT = σ0.a aLAB j := by rw [hσ1, upd_eq, hjv, hC'.lab]
  have e1 : ∀ y, y ≠ sT → σ1.v y = σ.v y := fun y hy => by rw [hσ1]; exact upd_ne hy
  have a1 : σ1.a = σ.a := by rw [hσ1]; rfl
  have hF1 : Frame InitVar BArr σs σ1 := by rw [hσ1]; exact hS.fr.setV _ _ (by simp [InitVar])
  have hS1 : SInv n σ0 σs σ1 j := by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, -⟩ := hS
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hF1⟩ <;>
      simp only [a1, e1 sQT (by decide), e1 sQH (by decide), e1 sRCH (by decide)] <;> assumption
  -- the skip case
  have hskip : σ0.a aLAB j ≠ 1 → SInv n σ0 σs σ1 (j + 1) := by
    intro hne
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hS1
    refine ⟨by omega, b2, b3, fun k hk => ⟨by have := (b4 k hk).1; omega, (b4 k hk).2⟩, b5,
      fun x hx => ?_, fun v hv hl => ?_, b8⟩
    · rw [b6 x hx]
      by_cases hxj : x = j
      · subst hxj; simp [hne]
      · congr 1; apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
    · rcases Nat.lt_or_ge v j with h | h
      · exact b7 v h hl
      · obtain rfl : v = j := by omega
        exact absurd hl hne
  have v1 : σ1.v vN = σ.v vN := e1 _ (by decide)
  have i1 : σ1.v sI = j := by rw [e1 _ (by decide), hjv]
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR1 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), t1, e1 vZ (by decide),
      hC'.Z] at hc
    refine Runs.ite (fun hc' => ?_) (fun hc' => ?_)
    · rw [cLe_eval hL hR1 (nv_lt n sT (by decide)) (nv_lt n vONE (by decide)), t1, e1 vONE (by decide),
        hC'.ONE] at hc'
      have hl : σ0.a aLAB j = 1 := by omega
      have hqt1 : σ1.v sQT ≤ j := hS1.qt
      refine (runs_seta hL hR1 (arr_lt n aVS (by decide)) (nv_lt n sI (by decide))
        (nv_lt n vONE (by decide)) (by rw [asize_hi n aVS (by decide) (by decide), i1]; omega)).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      refine (runs_seta hL hR2 (arr_lt n aPAR (by decide)) (nv_lt n sI (by decide))
        (nv_lt n vZ (by decide)) (by rw [asize_hi n aPAR (by decide) (by decide)]; simp; omega)).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      refine (runs_seta hL hR3 (arr_lt n aQ (by decide)) (nv_lt n sQT (by decide))
        (nv_lt n sI (by decide)) (by rw [asize_hi n aQ (by decide) (by decide)]; simp; omega)).then ?_
      rintro m4 _ ⟨rfl, hR4⟩
      refine (runs_incv hL hR4 (writable n sQT (by decide) (by decide))).mono ?_
      rintro m5 _ ⟨rfl, hR5⟩
      refine ⟨by omega, _, hR5, ?_, ?_, ?_⟩
      · simp [Function.update_of_ne (show sI ≠ sQT by decide), i1]
      · simp [Function.update_of_ne (show vN ≠ sQT by decide), v1]
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hS1
      have eV : σ1.v vONE = 1 := by rw [e1 _ (by decide)]; exact hC'.ONE
      have eZ : σ1.v vZ = 0 := by rw [e1 _ (by decide)]; exact hC'.Z
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [upd_eq]; simp only [AState.setA_v]; omega
      · simp [Function.update_of_ne (show sQH ≠ sQT by decide), b2]
      · simp [Function.update_of_ne (show sRCH ≠ sQT by decide), b3]
      · intro k hk
        simp only [AState.setV_v, AState.setV_a, AState.setA_v, AState.setA_a, Function.update_self,
          Function.update_apply] at hk ⊢
        simp only [show (aQ = aPAR) = False by decide, show (aQ = aVS) = False by decide,
          show (aPAR = aVS) = False by decide, if_false, if_true, i1, eV, eZ]
        simp only [show (aPAR = aQ) = False by decide, show (aVS = aQ) = False by decide,
          show (aVS = aPAR) = False by decide, if_false]
        rcases Nat.lt_or_ge k (σ1.v sQT) with hk' | hk'
        · have hne : k ≠ σ1.v sQT := by omega
          obtain ⟨q1, q2, q3⟩ := b4 k hk'
          simp only [hne, if_false]
          refine ⟨by omega, q2, ?_⟩
          rw [Function.update_of_ne (by omega)]; exact q3
        · obtain rfl : k = σ1.v sQT := by omega
          simp [hl]
      · intro k k' hkk hk'
        simp only [AState.setV_v, AState.setV_a, AState.setA_v, AState.setA_a, Function.update_self,
          Function.update_apply, if_true] at hk' ⊢
        simp only [show (aQ = aPAR) = False by decide, show (aQ = aVS) = False by decide, if_false,
          if_true, i1]
        rw [if_neg (by omega)]
        rcases Nat.lt_or_ge k' (σ1.v sQT) with h' | h'
        · rw [if_neg (by omega)]; exact b5 k k' hkk h'
        · obtain rfl : k' = σ1.v sQT := by omega
          rw [if_pos rfl]; exact (b4 k (by omega)).1
      · intro x hx
        simp only [AState.setV_a, AState.setA_a, Function.update_self, Function.update_apply]
        simp only [show (aVS = aQ) = False by decide, show (aVS = aPAR) = False by decide, if_false,
          if_true, i1, eV]
        by_cases hxj : x = j
        · subst hxj; simp [hl]
        · rw [Function.update_of_ne hxj, b6 x hx]
          congr 1; apply propext; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
      · intro v hv hlv
        simp only [AState.setV_v, AState.setV_a, AState.setA_v, AState.setA_a, Function.update_self,
          Function.update_apply, if_true]
        simp only [show (aQ = aPAR) = False by decide, show (aQ = aVS) = False by decide, if_false,
          if_true, i1]
        rcases Nat.lt_or_ge v j with h | h
        · obtain ⟨k, hk, hkv⟩ := b7 v h hlv
          exact ⟨k, by omega, by rw [if_neg (by omega)]; exact hkv⟩
        · obtain rfl : v = j := by omega
          exact ⟨σ1.v sQT, by omega, by simp⟩
      · exact (((b8.setA _ _ _ (Or.inl rfl)).setA _ _ _ (Or.inr (Or.inl rfl))).setA _ _ _
          (Or.inr (Or.inr rfl))).setV _ _ (by simp [InitVar])
    · rw [cLe_eval hL hR1 (nv_lt n sT (by decide)) (nv_lt n vONE (by decide)), t1, e1 vONE (by decide),
        hC'.ONE] at hc'
      exact Runs.skip ⟨by omega, σ1, hR1, i1, v1, hskip (by omega)⟩
  · rw [cGt_eval hL hR1 (nv_lt n sT (by decide)) (nv_lt n vZ (by decide)), t1, e1 vZ (by decide),
      hC'.Z] at hc
    exact Runs.skip ⟨by omega, σ1, hR1, i1, v1, hskip (by omega)⟩

theorem binv_of_sinv {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σs σ : AState}
    (hS : SInv n σ0 σs σ n) : BInv n edge i σ0 σ := by
  classical
  have hqt := hS.qt
  have qinj : ∀ k < σ.v sQT, ∀ k' < σ.v sQT, σ.a aQ k = σ.a aQ k' → k = k' := by
    intro k hk k' hk' h
    rcases lt_trichotomy k k' with h1 | h1 | h1
    · have := hS.mono k k' h1 hk'; omega
    · exact h1
    · have := hS.mono k' k h1 hk; omega
  have hH : ∀ v < n, σ0.a aLAB v = 1 → (netOf n edge σ0 i).inH v := fun v hv hl =>
    ⟨hv, Or.inr (Or.inl hl)⟩
  refine ⟨by omega, by rw [hS.qh]; omega, fun k hk => by have := (hS.q k hk).1; omega, qinj,
    fun x hx => ?_, fun k hk => Or.inl ⟨(hS.q k hk).2.2, (hS.q k hk).1, (hS.q k hk).2.1,
      hH _ (hS.q k hk).1 (hS.q k hk).2.1⟩, fun k hk => ?_, fun v hv hpa _ => ?_,
    fun _ k hk => by rw [hS.qh] at hk; omega, fun _ k hk => by rw [hS.qh] at hk; omega,
    by rw [hS.rch]; omega, fun h => by rw [hS.rch] at h; omega⟩
  · rw [hS.vs x hx]
    by_cases h : x < n ∧ σ0.a aLAB x = 1
    · rw [if_pos h, if_pos (hS.cov x h.1 h.2)]
    · rw [if_neg h, if_neg]
      rintro ⟨k, hk, rfl⟩
      exact h ⟨(hS.q k hk).1, (hS.q k hk).2.1⟩
  · rw [dec_lt (hS.q k hk).1]; exact hH _ (hS.q k hk).1 (hS.q k hk).2.1
  · rw [hS.vs v (by omega), if_pos ⟨hv, hpa⟩]

def bfsInit (n : ℕ) : Stmt :=
  let L := layout n
  L.addv sN2 vN vN ;; clrStmt n aVS sN2 ;; L.setv sQH 0 ;; L.setv sQT 0 ;; L.setv sRCH 0 ;;
  L.forUpA sI vN (srcBody n)

theorem runs_bfsInit {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState} (σ : AState)
    (m : Mem) (hR : Rel (layout n) σ m) (hC : BCtx n σ0 σ) :
    Runs (bfsInit n) m (fun m' k => k ≤ 30 * n + 20 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      BInv n edge i σ0 σ' ∧ Frame InitVar BArr σ σ' ∧ σ'.v sQH = 0) := by
  have hL := layout_wf n
  unfold bfsInit
  refine (runs_addv hL hR (writable n sN2 (by decide) (by decide)) (nv_lt n vN (by decide))
    (nv_lt n vN (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  obtain ⟨σ1, hσ1, hR1⟩ := hR1.gen
  have hF1 : Frame InitVar BArr σ σ1 := by rw [hσ1]; exact Frame.of_setV _ _ (Or.inl rfl)
  have n1 : σ1.v sN2 = 2 * n := by rw [hσ1, upd_eq, hC.N]; ring
  refine (runs_clr n aVS sN2 (by decide) σ1 m1 hR1 (by rw [hF1.v vZ (by simp [InitVar])]; exact hC.Z)
    (by decide) (by decide) (by rw [n1, asize_hi n aVS (by decide) (by decide)]; omega)).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hF2, hV2⟩
  refine (runs_setv hL hR2 (writable n sQH (by decide) (by decide)) 0).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  refine (runs_setv hL hR3 (writable n sQT (by decide) (by decide)) 0).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_setv hL hR4 (writable n sRCH (by decide) (by decide)) 0).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  obtain ⟨σ5, hσ5, hR5⟩ := hR5.gen
  have hF5 : Frame InitVar BArr σ σ5 := by
    rw [hσ5]
    exact (((hF1.trans (hF2.mono (fun y h => Or.inr (Or.inl h)) (fun A h => Or.inl h))).setV _ _
      (by simp [InitVar])).setV _ _ (by simp [InitVar])).setV _ _ (by simp [InitVar])
  have hS5 : SInv n σ0 σ σ5 0 := by
    refine ⟨by rw [hσ5]; simp, by rw [hσ5]; simp, by rw [hσ5]; simp,
      fun k hk => by rw [hσ5] at hk; simp at hk, fun k k' _ hk' => by rw [hσ5] at hk'; simp at hk',
      fun x hx => ?_, fun v hv => absurd hv (by omega), hF5⟩
    rw [hσ5]; simp only [AState.setV_a]; rw [hV2 x, n1, if_pos hx]; simp
  have hN5 : σ5.v vN = n := by rw [hF5.v vN (by simp [InitVar])]; exact hC.N
  have := runs_forUpA hL sI vN (srcBody n)
    (fun j σ' acc => acc ≤ 1 + 19 * j ∧ SInv n σ0 σ σ' j)
    (fun m' acc => acc ≤ 2 + 19 * n ∧ ∃ σ', Rel (layout n) σ' m' ∧ SInv n σ0 σ σ' n)
    n (writable n sI (by decide) (by decide)) (nv_lt n vN (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2⟩ => ⟨h1, by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h2
      exact ⟨by rw [upd_ne (by decide)]; exact b1, by rw [upd_ne (by decide)]; exact b2,
        by rw [upd_ne (by decide)]; exact b3, by rw [upd_ne (by decide)]; exact b4,
        by rw [upd_ne (by decide)]; exact b5, b6, by rw [upd_ne (by decide)]; exact b7,
        b8.setV _ _ (by simp [InitVar])⟩⟩)
    (by
      intro j σ' m' acc hj hR' hjv hNv ⟨h1, h2⟩
      refine (runs_srcBody σ' m' hR' hC j hj hjv h2).mono ?_
      rintro m'' k ⟨hk, σ'', hR'', hj'', hN'', hS''⟩
      exact ⟨σ'', hR'', hj'', by rw [hN'', hNv], by omega, hS''⟩)
    (fun σ' m' acc hR' _ _ ⟨h1, h2⟩ => ⟨by omega, σ', hR', h2⟩)
    σ5 m5 0 hR5 hN5 ⟨by omega, hS5⟩
  refine this.mono ?_
  rintro m' k ⟨hk, σ', hR', hS'⟩
  exact ⟨by omega, σ', hR', binv_of_sinv hS', hS'.fr, hS'.qh⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpBFS13.lean =====
section
/-! # BFS: the whole search -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

def bfsStmt (n : ℕ) : Stmt := bfsInit n ;; bfsLoop n

def BFSVar (x : ℕ) : Prop := InitVar x ∨ StepVar x

theorem bfsVar_sp (x : ℕ) (h : BFSVar x) : SpVar x := by
  rcases h with h | h
  · exact initVar_sp x h
  · exact stepVar_sp x h

def bfsCost (n : ℕ) (edge : Fin n → Fin n → Bool) : ℕ := 200 * n + 30 + 45 * Dsum n edge

theorem runs_bfs {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState}
    (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hC : BCtx n σ0 σ) (hG : GCtx n edge i σ0) :
    Runs (bfsStmt n) m (fun m' k => k ≤ bfsCost n edge ∧
      ∃ σ', Rel (layout n) σ' m' ∧ BInv n edge i σ0 σ' ∧ Frame BFSVar BArr σ σ' ∧
      (σ'.v sRCH = 0 → σ'.v sQH = σ'.v sQT)) := by
  unfold bfsStmt
  refine (runs_bfsInit (edge := edge) (i := i) σ m hR hC).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, hB1, hF1, hqh1⟩
  have hC1 : BCtx n σ0 σ1 := hC.frame hF1 initVar_sp (fun A h => h)
  refine (runs_bfsLoop σ1 m1 hR1 hB1 hC1 hG hqh1).mono ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hB2, hF2, hfin⟩
  refine ⟨by unfold bfsCost; omega, σ2, hR2, hB2,
    (hF1.mono (fun y h => Or.inl h) (fun A h => h)).trans (hF2.mono (fun y h => Or.inr h) (fun A h => h)),
    hfin⟩

/-- Visited split nodes after a failed search are closed under residual arcs. -/
theorem bfs_closed {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState}
    (hB : BInv n edge i σ0 σ) (h0 : σ.v sRCH = 0) (hqq : σ.v sQH = σ.v sQT) :
    ∀ x < 2 * n, σ.a aVS x = 1 → ∀ y < 2 * n,
      Flow.Res (netOf n edge σ0 i) (FS σ0) (dec n x) (dec n y) → σ.a aVS y = 1 := by
  classical
  intro x hx hv y hy hres
  rw [hB.vs x hx] at hv
  split_ifs at hv with h
  · obtain ⟨k, hk, rfl⟩ := h
    exact hB.cl h0 k (by omega) y hy hres

theorem bfs_nopb {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState}
    (hB : BInv n edge i σ0 σ) (h0 : σ.v sRCH = 0) (hqq : σ.v sQH = σ.v sQT) :
    ∀ v < n, (netOf n edge σ0 i).pb v → σ.a aVS (n + v) ≠ 1 := by
  classical
  intro v hv hpb hvs
  rw [hB.vs _ (by omega)] at hvs
  split_ifs at hvs with h
  · obtain ⟨k, hk, hkv⟩ := h
    exact hB.nopb h0 k (by omega) (by omega) (by rw [hkv]; simpa using hpb)

end Solver
end WSL
end

-- ===== from Solutions/WS/SpChain.lean =====
section
/-! # The BFS parent pointers encode an augmenting path -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

/-- A path read off the parent pointers, ending at the out-copy of `b m`. -/
structure CPath (n : ℕ) (edge : Fin n → Fin n → Bool) (i : ℕ) (σ0 σ : AState) (m : ℕ)
    (a b : ℕ → ℕ) : Prop where
  alt : ∀ j ≤ m, a j < n
  blt : ∀ j ≤ m, b j < n
  head : (netOf n edge σ0 i).pa (a 0) ∧ (netOf n edge σ0 i).inH (a 0)
  inArc : ∀ j ≤ m, (b j = a j ∧ (FS σ0).fv (a j) = 0 ∧ (netOf n edge σ0 i).inH (a j)) ∨
    (FS σ0).pred (a j) = b j + 2
  outArc : ∀ j < m, ((netOf n edge σ0 i).adj (b j) (a (j + 1)) ∧ (netOf n edge σ0 i).inH (b j) ∧
    (netOf n edge σ0 i).inH (a (j + 1))) ∨ (a (j + 1) = b j ∧ (FS σ0).fv (b j) = 1)
  par0 : σ.a aPAR (a 0) = 0
  parA : ∀ j ≤ m, σ.a aPAR (n + b j) = a j + 1
  parB : ∀ j, 1 ≤ j → j ≤ m → σ.a aPAR (a j) = n + b (j - 1) + 1

/-- With queue positions. -/
structure CAux (n : ℕ) (edge : Fin n → Fin n → Bool) (i : ℕ) (σ0 σ : AState) (m : ℕ)
    (a b ka kb : ℕ → ℕ) : Prop where
  P : CPath n edge i σ0 σ m a b
  kq : ∀ j ≤ m, ka j < kb j ∧ σ.a aQ (ka j) = a j ∧ σ.a aQ (kb j) = n + b j
  kstep : ∀ j < m, kb j < ka (j + 1)

def extF (f : ℕ → ℕ) (m x : ℕ) : ℕ → ℕ := fun j => if j ≤ m then f j else x

@[simp] theorem extF_le {f : ℕ → ℕ} {m x j : ℕ} (h : j ≤ m) : extF f m x j = f j := by
  simp [extF, h]
@[simp] theorem extF_succ {f : ℕ → ℕ} {m x : ℕ} : extF f m x (m + 1) = x := by simp [extF]

theorem chain_aux {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState}
    (hB : BInv n edge i σ0 σ) :
    ∀ k, k < σ.v sQT → n ≤ σ.a aQ k →
      ∃ m a b ka kb, CAux n edge i σ0 σ m a b ka kb ∧ kb m = k ∧ b m = σ.a aQ k - n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk hn
  have hlt := hB.qlt k hk
  set v := σ.a aQ k - n with hv
  have hQk : σ.a aQ k = n + v := by omega
  rcases hB.par k hk with ⟨-, h, -⟩ | ⟨k1, hk1, hp1, hr1⟩
  · omega
  have hdk : dec n (σ.a aQ k) = (v, true) := by rw [hQk]; exact dec_ge
  rw [hdk] at hr1
  have ha1 : σ.a aQ k1 < n := by
    by_contra h
    rw [dec, if_neg h] at hr1; exact hr1
  set a1 := σ.a aQ k1 with ha1d
  rw [dec_lt ha1] at hr1
  have hvn : v < n := by omega
  rcases hB.par k1 (by omega) with ⟨hp0, -, hpa, hH⟩ | ⟨k2, hk2, hp2, hr2⟩
  · -- the in-copy is a source
    refine ⟨0, fun _ => a1, fun _ => v, fun _ => k1, fun _ => k, ⟨⟨fun _ _ => ha1, fun _ _ => hvn,
      ⟨hpa, hH⟩, fun _ _ => hr1.imp (fun h => ⟨h.1, h.2⟩) id, fun j hj => absurd hj (by omega), hp0,
      fun j _ => by rw [← hQk, hp1], fun j h1 h2 => absurd h2 (by omega)⟩,
      fun _ _ => ⟨hk1, rfl, hQk⟩, fun j hj => absurd hj (by omega)⟩, rfl, rfl⟩
  · -- the in-copy has an out-copy parent
    have hd1 : dec n (σ.a aQ k1) = (a1, false) := dec_lt ha1
    rw [hd1] at hr2
    have hq2 : n ≤ σ.a aQ k2 := by
      by_contra h
      rw [dec_lt (by omega : σ.a aQ k2 < n)] at hr2; exact hr2
    obtain ⟨m', a', b', ka', kb', hA, hkb, hbm⟩ := ih k2 (by omega) (by omega) hq2
    have hd2 : dec n (σ.a aQ k2) = (b' m', true) := by
      rw [hbm, dec, if_neg (by omega)]
    rw [hd2] at hr2
    refine ⟨m' + 1, extF a' m' a1, extF b' m' v, extF ka' m' k1, extF kb' m' k, ⟨⟨?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩, ?_, ?_⟩, by simp, by simp⟩
    · intro j hj
      rcases Nat.lt_or_ge j (m' + 1) with h | h
      · rw [extF_le (by omega)]; exact hA.P.alt j (by omega)
      · obtain rfl : j = m' + 1 := by omega
        simpa using ha1
    · intro j hj
      rcases Nat.lt_or_ge j (m' + 1) with h | h
      · rw [extF_le (by omega)]; exact hA.P.blt j (by omega)
      · obtain rfl : j = m' + 1 := by omega
        simpa using hvn
    · rw [extF_le (Nat.zero_le _)]; exact hA.P.head
    · intro j hj
      rcases Nat.lt_or_ge j (m' + 1) with h | h
      · rw [extF_le (by omega), extF_le (by omega)]; exact hA.P.inArc j (by omega)
      · obtain rfl : j = m' + 1 := by omega
        rw [extF_succ, extF_succ]; exact hr1.imp (fun h => ⟨h.1, h.2⟩) id
    · intro j hj
      rcases Nat.lt_or_ge j m' with h | h
      · rw [extF_le (by omega), extF_le (by omega)]; exact hA.P.outArc j h
      · obtain rfl : j = m' := by omega
        rw [extF_le le_rfl, extF_succ]
        exact hr2.imp (fun h => h) (fun h => h)
    · rw [extF_le (Nat.zero_le _)]; exact hA.P.par0
    · intro j hj
      rcases Nat.lt_or_ge j (m' + 1) with h | h
      · rw [extF_le (by omega), extF_le (by omega)]; exact hA.P.parA j (by omega)
      · obtain rfl : j = m' + 1 := by omega
        rw [extF_succ, extF_succ, ← hQk, hp1]
    · intro j h1 h2
      rcases Nat.lt_or_ge j (m' + 1) with h | h
      · rw [extF_le (by omega), extF_le (by omega)]; exact hA.P.parB j h1 (by omega)
      · obtain rfl : j = m' + 1 := by omega
        rw [extF_succ, show m' + 1 - 1 = m' by omega, extF_le le_rfl, hp2, hbm]
        omega
    · intro j hj
      rcases Nat.lt_or_ge j (m' + 1) with h | h
      · rw [extF_le (by omega), extF_le (by omega), extF_le (by omega), extF_le (by omega)]
        exact hA.kq j (by omega)
      · obtain rfl : j = m' + 1 := by omega
        simp only [extF_succ]; exact ⟨hk1, rfl, hQk⟩
    · intro j hj
      rcases Nat.lt_or_ge j m' with h | h
      · rw [extF_le (by omega), extF_le (by omega)]; exact hA.kstep j h
      · obtain rfl : j = m' := by omega
        rw [extF_le le_rfl, extF_succ, hkb]; exact hk2

theorem caux_inj {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState} {m : ℕ}
    {a b ka kb : ℕ → ℕ} (hB : BInv n edge i σ0 σ) (hA : CAux n edge i σ0 σ m a b ka kb)
    (hlt : kb m < σ.v sQT) : Flow.Inj m a b := by
  have mono : ∀ i j, i < j → j ≤ m → kb i < ka j ∧ ka i < ka j ∧ kb i < kb j := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ihj =>
      have hs := hA.kstep j (by omega)
      have h1 := (hA.kq j (by omega)).1
      have h2 := (hA.kq (j + 1) hj).1
      rcases Nat.lt_or_ge i j with h | h
      · obtain ⟨c1, c2, c3⟩ := ihj h (by omega); omega
      · obtain rfl : i = j := by omega
        omega
  have kbm : ∀ j ≤ m, kb j ≤ kb m := by
    intro j hj
    rcases Nat.lt_or_ge j m with h | h
    · exact le_of_lt (mono j m h le_rfl).2.2
    · obtain rfl : j = m := by omega
      exact le_rfl
  refine ⟨fun i hi j hj h => ?_, fun i hi j hj h => ?_⟩
  · have e : ka i = ka j := hB.qinj _ (by have := (hA.kq i hi).1; have := kbm i hi; omega) _
      (by have := (hA.kq j hj).1; have := kbm j hj; omega)
      (by rw [(hA.kq i hi).2.1, (hA.kq j hj).2.1, h])
    rcases lt_trichotomy i j with c | c | c
    · have := (mono i j c hj).2.1; omega
    · exact c
    · have := (mono j i c hi).2.1; omega
  · have e : kb i = kb j := hB.qinj _ (by have := kbm i hi; omega) _ (by have := kbm j hj; omega)
      (by rw [(hA.kq i hi).2.2, (hA.kq j hj).2.2, h])
    rcases lt_trichotomy i j with c | c | c
    · have := (mono i j c hj).2.2; omega
    · exact c
    · have := (mono j i c hi).2.2; omega

/-- After a successful search: an augmenting path with its parent-pointer encoding. -/
theorem bfs_path {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState}
    (hB : BInv n edge i σ0 σ) (h1 : σ.v sRCH = 1) :
    ∃ m a b, CPath n edge i σ0 σ m a b ∧ Flow.Inj m a b ∧ b m = σ.v sE ∧
      Flow.APath n (netOf n edge σ0 i) (FS σ0) m a b := by
  classical
  obtain ⟨hE, hpb, hvs⟩ := hB.rchE h1
  rw [hB.vs _ (by omega)] at hvs
  split_ifs at hvs with h
  · obtain ⟨k, hk, hkq⟩ := h
    obtain ⟨m, a, b, ka, kb, hA, hkb, hbm⟩ := chain_aux hB k hk (by omega)
    have hI := caux_inj hB hA (by rw [hkb]; exact hk)
    have hbE : b m = σ.v sE := by rw [hbm, hkq]; omega
    refine ⟨m, a, b, hA.P, hI, hbE, ⟨hA.P.alt, hA.P.blt, hI.ainj, hI.binj, hA.P.head,
      by rw [hbE]; exact hpb, hA.P.inArc, hA.P.outArc⟩⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpAug1.lean =====
section
/-! # Augmentation on the RAM: the loop body -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Flow

@[simp] theorem fs_setV (σ : AState) (x c : ℕ) : FS (σ.setV x c) = FS σ := rfl
theorem fs_setFV (σ : AState) (j c : ℕ) : FS (σ.setA aFV j c) = (FS σ).setFv j c := by
  simp [FS, FState.setFv]
theorem fs_setPRD (σ : AState) (j c : ℕ) : FS (σ.setA aPRD j c) = (FS σ).setPred j c := by
  simp [FS, FState.setPred]
theorem fs_setSUC (σ : AState) (j c : ℕ) : FS (σ.setA aSUC j c) = (FS σ).setSucc j c := by
  simp [FS, FState.setSucc]

/-- `sC := [x = y]`. -/
def eqStmt (n x y : ℕ) : Stmt :=
  let L := layout n
  L.setv sC 0 ;; .ite (L.cLe x y) (.ite (L.cLe y x) (L.setv sC 1) .skip) .skip

theorem runs_eq {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (x y : ℕ) (hx : x < 101)
    (hy : y < 101) (hxc : x ≠ sC) (hyc : y ≠ sC) :
    Runs (eqStmt n x y) m (fun m' k => k ≤ 6 ∧ ∃ c, Rel (layout n) (σ.setV sC c) m' ∧
      (0 < c ↔ σ.v x = σ.v y)) := by
  have hL := layout_wf n
  unfold eqStmt
  refine (runs_setv hL hR (writable n sC (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cLe_eval hL hR1 (nv_lt n x hx) (nv_lt n y hy), upd_ne hxc, upd_ne hyc] at hc
    refine Runs.ite (fun hc' => ?_) (fun hc' => ?_)
    · rw [cLe_eval hL hR1 (nv_lt n y hy) (nv_lt n x hx), upd_ne hxc, upd_ne hyc] at hc'
      refine (runs_setv hL hR1 (writable n sC (by decide) (by decide)) 1).mono ?_
      rintro m2 k ⟨rfl, hR2⟩
      refine ⟨by omega, 1, ?_, ⟨fun _ => by omega, fun _ => by omega⟩⟩
      have : (σ.setV sC 0).setV sC 1 = σ.setV sC 1 := by
        simp only [AState.setV, Function.update_idem]
      rw [← this]; exact hR2
    · rw [cLe_eval hL hR1 (nv_lt n y hy) (nv_lt n x hx), upd_ne hxc, upd_ne hyc] at hc'
      exact Runs.skip ⟨by omega, 0, hR1, ⟨fun h => by omega, fun h => by omega⟩⟩
  · rw [cLe_eval hL hR1 (nv_lt n x hx) (nv_lt n y hy), upd_ne hxc, upd_ne hyc] at hc
    exact Runs.skip ⟨by omega, 0, hR1, ⟨fun h => by omega, fun h => by omega⟩⟩

def augOut (n : ℕ) : Stmt :=
  let L := layout n
  L.decv sP ;; L.subv sV sX vN ;; eqStmt n sP sV ;;
  .ite (L.cGt sC vZ) (L.seta aFV sP vONE) .skip ;; L.addv sX vZ sP

def augIn (n : ℕ) : Stmt :=
  let L := layout n
  .ite (L.cLe sP vZ) (L.seta aPRD sX vONE ;; L.setv sM 0)
    (L.decv sP ;; L.subv sU sP vN ;; eqStmt n sU sX ;;
     .ite (L.cGt sC vZ) (L.seta aFV sX vZ ;; L.seta aPRD sX vZ ;; L.seta aSUC sX vZ)
       (L.addv sT sX vONE ;; L.incv sT ;; L.seta aSUC sU sT ;; L.addv sT sU vONE ;; L.incv sT ;;
        L.seta aPRD sX sT) ;;
     L.addv sX vZ sP)

def augBody (n : ℕ) : Stmt :=
  let L := layout n
  L.geta sP aPAR sX ;; .ite (L.cGt vN sX) (augIn n) (augOut n)

def AugVar (x : ℕ) : Prop := x = sP ∨ x = sX ∨ x = sU ∨ x = sV ∨ x = sC ∨ x = sT ∨ x = sM
def AugArr (A : ℕ) : Prop := A = aFV ∨ A = aPRD ∨ A = aSUC

/-- Constants and the parent array during the augmentation. -/
structure ACtx (n : ℕ) (σs σ : AState) : Prop where
  N : σ.v vN = n
  Z : σ.v vZ = 0
  ONE : σ.v vONE = 1
  par : σ.a aPAR = σs.a aPAR

theorem ACtx.frame {n : ℕ} {σs σ σ' : AState} (h : ACtx n σs σ) (hF : Frame AugVar AugArr σ σ') :
    ACtx n σs σ' :=
  ⟨by rw [hF.v vN (by unfold AugVar; decide)]; exact h.N,
   by rw [hF.v vZ (by unfold AugVar; decide)]; exact h.Z,
   by rw [hF.v vONE (by unfold AugVar; decide)]; exact h.ONE,
   by rw [hF.a aPAR (by unfold AugArr; decide)]; exact h.par⟩

theorem runs_augOut {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σs : AState} {m : ℕ}
    {a b : ℕ → ℕ} (hP : CPath n edge i σ0 σs m a b) (hI : Inj m a b) (F : FState)
    (σ : AState) (mm : Mem) (hR : Rel (layout n) σ mm) (hA : ACtx n σs σ) {J : ℕ} (hJ : J ≤ m)
    (hx : σ.v sX = n + b J) (hp : σ.v sP = a J + 1) (hF : FS σ = augT F m a b (J + 1) J false) :
    Runs (augOut n) mm (fun m' k => k ≤ 20 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame AugVar AugArr σ σ' ∧ σ'.v sX = a J ∧ FS σ' = augT F m a b J J false ∧
      σ'.v sM = σ.v sM) := by
  have hL := layout_wf n
  unfold augOut
  have haJ := hP.alt J hJ
  refine (runs_decv hL hR (writable n sP (by decide) (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_subv hL hR1 (writable n sV (by decide) (by decide)) (nv_lt n sX (by decide))
    (nv_lt n vN (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have p2 : σ2.v sP = a J := by rw [hσ2, upd_ne (by decide), upd_eq, hp]; simp
  have v2 : σ2.v sV = b J := by
    rw [hσ2, upd_eq, upd_ne (by decide), upd_ne (by decide), hx, hA.N]; simp
  have hF2 : Frame AugVar AugArr σ σ2 := by
    rw [hσ2]; exact (Frame.of_setV _ _ (Or.inl rfl)).setV _ _ (by simp [AugVar])
  have hA2 := hA.frame hF2
  refine (runs_eq σ2 m2 hR2 sP sV (by decide) (by decide) (by decide) (by decide)).then ?_
  rintro m3 k3 ⟨hk3, c, hR3, hc⟩
  rw [p2, v2] at hc
  have hF3 : Frame AugVar AugArr σ (σ2.setV sC c) := hF2.setV _ _ (by simp [AugVar])
  have hA3 := hA.frame hF3
  have hite : Runs (.ite ((layout n).cGt sC vZ) ((layout n).seta aFV sP vONE) .skip) m3
      (fun m' k => k ≤ 4 ∧ ∃ σ', Rel (layout n) σ' m' ∧ Frame AugVar AugArr σ σ' ∧
        σ'.v sP = a J ∧ σ'.v sM = σ.v sM ∧ FS σ' = augT F m a b J J false) := by
    refine Runs.ite (fun h => ?_) (fun h => ?_)
    · rw [cGt_eval hL hR3 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), upd_eq, hA3.Z] at h
      have hbd : (σ2.setV sC c).v sP < (layout n).asize aFV := by
        rw [asize_hi n aFV (by decide) (by decide), upd_ne (by decide), p2]; omega
      refine (runs_seta hL hR3 (arr_lt n aFV (by decide)) (nv_lt n sP (by decide))
        (nv_lt n vONE (by decide)) hbd).mono ?_
      rintro m4 k ⟨rfl, hR4⟩
      refine ⟨by omega, _, hR4, hF3.setA _ _ _ (Or.inl rfl), by simp [p2], ?_, ?_⟩
      · simp only [AState.setA_v]; rw [upd_ne (by decide), hσ2, upd_ne (by decide), upd_ne (by decide)]
      · rw [fs_setFV, fs_setV, upd_ne (show sP ≠ sC by decide), p2, upd_ne (show vONE ≠ sC by decide),
          hA2.ONE, hσ2, fs_setV, fs_setV, hF, augT_stepA hI hJ, if_pos (hc.1 h)]
    · rw [cGt_eval hL hR3 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), upd_eq, hA3.Z] at h
      refine Runs.skip ⟨by omega, _, hR3, hF3, by rw [upd_ne (by decide), p2],
        by rw [upd_ne (by decide), hσ2, upd_ne (by decide), upd_ne (by decide)], ?_⟩
      rw [fs_setV, hσ2, fs_setV, fs_setV, hF, augT_stepA hI hJ, if_neg (fun e => h (hc.2 e))]
  refine hite.then ?_
  rintro m4 k4 ⟨hk4, σ4, hR4, hF4, p4, M4, hFS4⟩
  have hA4 := hA.frame hF4
  refine (runs_addv hL hR4 (writable n sX (by decide) (by decide)) (nv_lt n vZ (by decide))
    (nv_lt n sP (by decide))).mono ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine ⟨by omega, _, hR5, hF4.setV _ _ (by simp [AugVar]), by rw [upd_eq, hA4.Z, p4]; simp,
    by rw [fs_setV]; exact hFS4, by rw [upd_ne (by decide), M4]⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpAug2.lean =====
section
/-! # Augmentation on the RAM: the in-copy cases -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Flow

theorem runs_augIn0 {n : ℕ} {m : ℕ} {a b : ℕ → ℕ} (hI : Inj m a b) (F : FState) {σs : AState}
    (σ : AState) (mm : Mem) (hR : Rel (layout n) σ mm) (hA : ACtx n σs σ) (ha0 : a 0 < n)
    (hx : σ.v sX = a 0) (hp : σ.v sP = 0) (hF : FS σ = augT F m a b 0 0 false) :
    Runs (augIn n) mm (fun m' k => k ≤ 30 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame AugVar AugArr σ σ' ∧ FS σ' = augF F m a b ∧ σ'.v sM = 0) := by
  have hL := layout_wf n
  unfold augIn
  refine Runs.ite (fun h => ?_) (fun h => ?_)
  · refine (runs_seta hL hR (arr_lt n aPRD (by decide)) (nv_lt n sX (by decide))
      (nv_lt n vONE (by decide)) (by rw [asize_hi n aPRD (by decide) (by decide), hx]; omega)).then ?_
    rintro m1 _ ⟨rfl, hR1⟩
    refine (runs_setv hL hR1 (writable n sM (by decide) (by decide)) 0).mono ?_
    rintro m2 k ⟨rfl, hR2⟩
    refine ⟨by omega, _, hR2, (Frame.refl σ |>.setA _ _ _ (Or.inr (Or.inl rfl))).setV _ _ (by simp [AugVar]),
      ?_, by simp⟩
    rw [fs_setV, fs_setPRD, hF, hx, hA.ONE, ← augT_src hI, augT_final hI]
  · rw [cLe_eval hL hR (nv_lt n sP (by decide)) (nv_lt n vZ (by decide)), hp, hA.Z] at h
    exact absurd le_rfl h

theorem runs_augInJ {n : ℕ} {m : ℕ} {a b : ℕ → ℕ} (hI : Inj m a b) (F : FState) {σs : AState}
    (σ : AState) (mm : Mem) (hR : Rel (layout n) σ mm) (hA : ACtx n σs σ) {J : ℕ} (hJ1 : 1 ≤ J)
    (hJ : J ≤ m) (haJ : a J < n) (hbJ : b (J - 1) < n)
    (hx : σ.v sX = a J) (hp : σ.v sP = n + b (J - 1) + 1) (hF : FS σ = augT F m a b J J false) :
    Runs (augIn n) mm (fun m' k => k ≤ 30 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame AugVar AugArr σ σ' ∧ σ'.v sX = n + b (J - 1) ∧ FS σ' = augT F m a b J (J - 1) false ∧
      σ'.v sM = σ.v sM) := by
  have hL := layout_wf n
  unfold augIn
  refine Runs.ite (fun h => ?_) (fun h => ?_)
  · rw [cLe_eval hL hR (nv_lt n sP (by decide)) (nv_lt n vZ (by decide)), hp, hA.Z] at h
    omega
  refine (runs_decv hL hR (writable n sP (by decide) (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_subv hL hR1 (writable n sU (by decide) (by decide)) (nv_lt n sP (by decide))
    (nv_lt n vN (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have p2 : σ2.v sP = n + b (J - 1) := by rw [hσ2, upd_ne (by decide), upd_eq, hp]; simp
  have u2 : σ2.v sU = b (J - 1) := by
    rw [hσ2, upd_eq, upd_eq, upd_ne (by decide), hp, hA.N]; simp
  have x2 : σ2.v sX = a J := by rw [hσ2, upd_ne (by decide), upd_ne (by decide), hx]
  have hF2 : Frame AugVar AugArr σ σ2 := by
    rw [hσ2]; exact (Frame.of_setV _ _ (Or.inl rfl)).setV _ _ (by simp [AugVar])
  have hA2 := hA.frame hF2
  have M2 : σ2.v sM = σ.v sM := by rw [hσ2, upd_ne (by decide), upd_ne (by decide)]
  have FS2 : FS σ2 = FS σ := by rw [hσ2]; rfl
  refine (runs_eq σ2 m2 hR2 sU sX (by decide) (by decide) (by decide) (by decide)).then ?_
  rintro m3 k3 ⟨hk3, c, hR3, hc⟩
  rw [u2, x2] at hc
  set σ3 := σ2.setV sC c with hσ3
  have hF3 : Frame AugVar AugArr σ σ3 := hF2.setV _ _ (by simp [AugVar])
  have hA3 := hA.frame hF3
  have x3 : σ3.v sX = a J := by rw [hσ3, upd_ne (by decide), x2]
  have u3 : σ3.v sU = b (J - 1) := by rw [hσ3, upd_ne (by decide), u2]
  have p3 : σ3.v sP = n + b (J - 1) := by rw [hσ3, upd_ne (by decide), p2]
  have M3 : σ3.v sM = σ.v sM := by rw [hσ3, upd_ne (by decide), M2]
  have FS3 : FS σ3 = augT F m a b J J false := by rw [hσ3, fs_setV, FS2, hF]
  have hite : Runs (.ite ((layout n).cGt sC vZ)
      ((layout n).seta aFV sX vZ ;; (layout n).seta aPRD sX vZ ;; (layout n).seta aSUC sX vZ)
      ((layout n).addv sT sX vONE ;; (layout n).incv sT ;; (layout n).seta aSUC sU sT ;;
        (layout n).addv sT sU vONE ;; (layout n).incv sT ;; (layout n).seta aPRD sX sT)) m3
      (fun m' k => k ≤ 12 ∧ ∃ σ', Rel (layout n) σ' m' ∧ Frame AugVar AugArr σ σ' ∧
        σ'.v sP = n + b (J - 1) ∧ σ'.v sM = σ.v sM ∧ FS σ' = augT F m a b J (J - 1) false) := by
    refine Runs.ite (fun h => ?_) (fun h => ?_)
    · rw [cGt_eval hL hR3 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), hA3.Z] at h; rw [hσ3, upd_eq] at h
      have he := hc.1 h
      refine (runs_seta hL hR3 (arr_lt n aFV (by decide)) (nv_lt n sX (by decide))
        (nv_lt n vZ (by decide)) (by rw [asize_hi n aFV (by decide) (by decide), x3]; omega)).then ?_
      rintro m4 _ ⟨rfl, hR4⟩
      refine (runs_seta hL hR4 (arr_lt n aPRD (by decide)) (nv_lt n sX (by decide))
        (nv_lt n vZ (by decide)) (by simp only [AState.setA_v]; rw [asize_hi n aPRD (by decide) (by decide), x3]; omega)).then ?_
      rintro m5 _ ⟨rfl, hR5⟩
      refine (runs_seta hL hR5 (arr_lt n aSUC (by decide)) (nv_lt n sX (by decide))
        (nv_lt n vZ (by decide)) (by simp only [AState.setA_v]; rw [asize_hi n aSUC (by decide) (by decide), x3]; omega)).mono ?_
      rintro m6 k ⟨rfl, hR6⟩
      refine ⟨by omega, _, hR6, ((hF3.setA _ _ _ (Or.inl rfl)).setA _ _ _ (Or.inr (Or.inl rfl))).setA _ _ _
        (Or.inr (Or.inr rfl)), by simp only [AState.setA_v]; exact p3, by simp only [AState.setA_v]; exact M3, ?_⟩
      rw [fs_setSUC, fs_setPRD, fs_setFV]
      simp only [AState.setA_v]
      rw [FS3, x3, hA3.Z, augT_stepB hI hJ1 hJ, if_pos he.symm]
    · rw [cGt_eval hL hR3 (nv_lt n sC (by decide)) (nv_lt n vZ (by decide)), hA3.Z] at h; rw [hσ3, upd_eq] at h
      have hne : a J ≠ b (J - 1) := fun e => h (hc.2 e.symm)
      refine (runs_addv hL hR3 (writable n sT (by decide) (by decide)) (nv_lt n sX (by decide))
        (nv_lt n vONE (by decide))).then ?_
      rintro m4 _ ⟨rfl, hR4⟩
      refine (runs_incv hL hR4 (writable n sT (by decide) (by decide))).then ?_
      rintro m5 _ ⟨rfl, hR5⟩
      obtain ⟨σ5, hσ5, hR5⟩ := hR5.gen
      have t5 : σ5.v sT = a J + 2 := by rw [hσ5, upd_eq, upd_eq, x3, hA3.ONE]
      have e5 : ∀ y, y ≠ sT → σ5.v y = σ3.v y := fun y hy => by rw [hσ5, upd_ne hy, upd_ne hy]
      have a5 : σ5.a = σ3.a := by rw [hσ5]; rfl
      refine (runs_seta hL hR5 (arr_lt n aSUC (by decide)) (nv_lt n sU (by decide))
        (nv_lt n sT (by decide)) (by rw [asize_hi n aSUC (by decide) (by decide), e5 _ (by decide), u3]; omega)).then ?_
      rintro m6 _ ⟨rfl, hR6⟩
      refine (runs_addv hL hR6 (writable n sT (by decide) (by decide)) (nv_lt n sU (by decide))
        (nv_lt n vONE (by decide))).then ?_
      rintro m7 _ ⟨rfl, hR7⟩
      refine (runs_incv hL hR7 (writable n sT (by decide) (by decide))).then ?_
      rintro m8 _ ⟨rfl, hR8⟩
      obtain ⟨σ8, hσ8, hR8⟩ := hR8.gen
      have t8 : σ8.v sT = b (J - 1) + 2 := by
        rw [hσ8, upd_eq, upd_eq]; simp only [AState.setA_v]; rw [e5 _ (by decide), e5 _ (by decide), u3, hA3.ONE]
      have e8 : ∀ y, y ≠ sT → σ8.v y = σ3.v y := fun y hy => by
        rw [hσ8, upd_ne hy, upd_ne hy]; simp only [AState.setA_v]; exact e5 y hy
      have a8 : σ8.a = (σ5.setA aSUC (σ5.v sU) (σ5.v sT)).a := by rw [hσ8]; rfl
      refine (runs_seta hL hR8 (arr_lt n aPRD (by decide)) (nv_lt n sX (by decide))
        (nv_lt n sT (by decide)) (by rw [asize_hi n aPRD (by decide) (by decide), e8 _ (by decide), x3]; omega)).mono ?_
      rintro m9 k ⟨rfl, hR9⟩
      refine ⟨by omega, _, hR9, ?_, by simp only [AState.setA_v]; rw [e8 _ (by decide), p3],
        by simp only [AState.setA_v]; rw [e8 _ (by decide), M3], ?_⟩
      · rw [hσ8, hσ5]
        exact (((((hF3.setV _ _ (by simp [AugVar])).setV _ _ (by simp [AugVar])).setA _ _ _
          (Or.inr (Or.inr rfl))).setV _ _ (by simp [AugVar])).setV _ _ (by simp [AugVar])).setA _ _ _
          (Or.inr (Or.inl rfl))
      · rw [fs_setPRD, e8 _ (by decide), x3, t8]
        have : FS σ8 = (FS σ3).setSucc (b (J - 1)) (a J + 2) := by
          rw [hσ8, fs_setV, fs_setV, fs_setSUC, e5 _ (by decide), u3, t5, hσ5, fs_setV, fs_setV]
        rw [this, FS3, augT_stepB hI hJ1 hJ, if_neg hne]
  refine hite.then ?_
  rintro m4 k4 ⟨hk4, σ4, hR4, hF4, p4, M4, hFS4⟩
  have hA4 := hA.frame hF4
  refine (runs_addv hL hR4 (writable n sX (by decide) (by decide)) (nv_lt n vZ (by decide))
    (nv_lt n sP (by decide))).mono ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine ⟨by omega, _, hR5, hF4.setV _ _ (by simp [AugVar]), by rw [upd_eq, hA4.Z, p4]; simp,
    by rw [fs_setV]; exact hFS4, by rw [upd_ne (by decide), M4]⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpAug3.lean =====
section
/-! # Augmentation on the RAM: the walk along the parent pointers -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Flow

theorem path_len_le {n m : ℕ} {a : ℕ → ℕ} (halt : ∀ j ≤ m, a j < n)
    (hinj : ∀ i ≤ m, ∀ j ≤ m, a i = a j → i = j) : m + 1 ≤ n := by
  have := Finset.card_le_card_of_injOn a (s := Finset.range (m + 1)) (t := Finset.range n)
    (fun j hj => by simp only [Finset.coe_range, Set.mem_Iio] at hj ⊢; exact halt j (by omega))
    (fun i hi j hj h => by
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      exact hinj i (by omega) j (by omega) h)
  simpa using this

def augStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.seta aSUC sE vONE ;; L.addv sX vN sE ;; L.setv sM 1 ;; .loop (L.cGt sM vZ) (augBody n)

theorem runs_aug {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 : AState} (σ : AState)
    (mm : Mem) (hR : Rel (layout n) σ mm) (hB : BInv n edge i σ0 σ) (hC : BCtx n σ0 σ)
    (h1 : σ.v sRCH = 1) (hFl : Flow.Inv n (netOf n edge σ0 i) (FS σ0)) :
    Runs (augStmt n) mm (fun m' k => k ≤ 80 * n + 10 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame AugVar AugArr σ σ' ∧ Flow.Inv n (netOf n edge σ0 i) (FS σ') ∧
      val n (FS σ') = val n (FS σ0) + 1) := by
  have hL := layout_wf n
  obtain ⟨m, a, b, hP, hI, hbE, hAP⟩ := bfs_path hB h1
  have hm := path_len_le hAP.alt hAP.ainj
  set F := FS σ0 with hFdef
  have hFσ : FS σ = F := by simp [FS, hFdef, hC.fv, hC.prd, hC.suc]
  have hA : ACtx n σ σ := ⟨hC.N, hC.Z, hC.ONE, rfl⟩
  have hirr : ∀ v, ¬ (netOf n edge σ0 i).adj v v := fun v h => h.1 rfl
  have hfin := augF_inv hFl hirr hAP
  unfold augStmt
  have hEn : σ.v sE < n := by rw [← hbE]; exact hAP.blt m le_rfl
  refine (runs_seta hL hR (arr_lt n aSUC (by decide)) (nv_lt n sE (by decide)) (nv_lt n vONE (by decide))
    (by rw [asize_hi n aSUC (by decide) (by decide)]; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_addv hL hR1 (writable n sX (by decide) (by decide)) (nv_lt n vN (by decide))
    (nv_lt n sE (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_setv hL hR2 (writable n sM (by decide) (by decide)) 1).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
  have hF3 : Frame AugVar AugArr σ σ3 := by
    rw [hσ3]; exact (((Frame.refl σ).setA _ _ _ (Or.inr (Or.inr rfl))).setV _ _ (by simp [AugVar])).setV _ _
      (by simp [AugVar])
  have x3 : σ3.v sX = n + b m := by
    rw [hσ3, upd_ne (by decide), upd_eq]; simp only [AState.setA_v]; rw [hC.N, hbE]
  have M3 : σ3.v sM = 1 := by rw [hσ3, upd_eq]
  have FS3 : FS σ3 = augT F m a b (m + 1) m false := by
    rw [hσ3, fs_setV, fs_setV, fs_setSUC, hFσ, ← hbE, hC.ONE, augT_base hI]
  set I : Mem → ℕ → ℕ → Prop := fun mm' acc v => ∃ σ', Rel (layout n) σ' mm' ∧
    Frame AugVar AugArr σ σ' ∧ acc ≤ 7 + 36 * (2 * m + 2 - v) ∧ v ≤ 2 * m + 2 ∧
    ((∃ J ≤ m, v = 2 * J + 2 ∧ σ'.v sX = n + b J ∧ FS σ' = augT F m a b (J + 1) J false ∧
        0 < σ'.v sM) ∨
     (∃ J ≤ m, v = 2 * J + 1 ∧ σ'.v sX = a J ∧ FS σ' = augT F m a b J J false ∧ 0 < σ'.v sM) ∨
     (v = 0 ∧ FS σ' = augF F m a b ∧ σ'.v sM = 0)) with hIdef
  have hloop := Runs.loop' (c := (layout n).cGt sM vZ) (b := augBody n) I
    (Q := fun mm' k => k ≤ 80 * n + 10 ∧ ∃ σ', Rel (layout n) σ' mm' ∧
      Frame AugVar AugArr σ σ' ∧ FS σ' = augF F m a b)
    (by
      rintro mm' acc v ⟨σ', hR', hF', hacc, hv, hph⟩ hcond
      have hA' := hA.frame hF'
      rw [cGt_eval hL hR' (nv_lt n sM (by decide)) (nv_lt n vZ (by decide)), hA'.Z] at hcond
      have hx' : σ'.v sX < 2 * n := by
        rcases hph with ⟨J, hJ, -, hx, -⟩ | ⟨J, hJ, -, hx, -⟩ | ⟨-, -, hM⟩
        · rw [hx]; have := hAP.blt J hJ; omega
        · rw [hx]; have := hAP.alt J hJ; omega
        · omega
      unfold augBody
      refine (runs_geta hL hR' (writable n sP (by decide) (by decide)) (arr_lt n aPAR (by decide))
        (nv_lt n sX (by decide)) (by rw [asize_hi n aPAR (by decide) (by decide)]; omega)).then ?_
      rintro m4 _ ⟨rfl, hR4⟩
      obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
      have hF4 : Frame AugVar AugArr σ σ4 := by rw [hσ4]; exact hF'.setV _ _ (Or.inl rfl)
      have hA4 := hA.frame hF4
      have p4 : σ4.v sP = σ.a aPAR (σ'.v sX) := by rw [hσ4, upd_eq, hA'.par]
      have x4 : σ4.v sX = σ'.v sX := by rw [hσ4, upd_ne (by decide)]
      have FS4 : FS σ4 = FS σ' := by rw [hσ4]; rfl
      have M4 : σ4.v sM = σ'.v sM := by rw [hσ4, upd_ne (by decide)]
      rcases hph with ⟨J, hJ, rfl, hx, hFS, -⟩ | ⟨J, hJ, rfl, hx, hFS, -⟩ | ⟨-, -, hM⟩
      · -- out-copy of `b J`
        refine Runs.ite (fun h => ?_) (fun h => ?_)
        · rw [cGt_eval hL hR4 (nv_lt n vN (by decide)) (nv_lt n sX (by decide)), x4, hx, hA4.N] at h
          omega
        refine (runs_augOut hP hI F σ4 m4 hR4 hA4 hJ (by rw [x4, hx]) (by rw [p4, hx, hP.parA J hJ])
          (by rw [FS4, hFS])).mono ?_
        rintro m5 k5 ⟨hk5, σ5, hR5, hF5, x5, FS5, M5⟩
        refine ⟨2 * J + 1, by omega, σ5, hR5, hF4.trans hF5, by omega, by omega,
          Or.inr (Or.inl ⟨J, hJ, rfl, x5, FS5, by rw [M5, M4]; exact hcond⟩)⟩
      · -- in-copy of `a J`
        refine Runs.ite (fun h => ?_) (fun h => ?_)
        · rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
          · subst hJ0
            refine (runs_augIn0 hI F σ4 m4 hR4 hA4 (hAP.alt 0 hJ) (by rw [x4, hx])
              (by rw [p4, hx, hP.par0]) (by rw [FS4, hFS])).mono ?_
            rintro m5 k5 ⟨hk5, σ5, hR5, hF5, FS5, M5⟩
            exact ⟨0, by omega, σ5, hR5, hF4.trans hF5, by omega, by omega, Or.inr (Or.inr ⟨rfl, FS5, M5⟩)⟩
          · refine (runs_augInJ hI F σ4 m4 hR4 hA4 hJ0 hJ (hAP.alt J hJ) (hAP.blt (J - 1) (by omega))
              (by rw [x4, hx]) (by rw [p4, hx, hP.parB J hJ0 hJ]) (by rw [FS4, hFS])).mono ?_
            rintro m5 k5 ⟨hk5, σ5, hR5, hF5, x5, FS5, M5⟩
            refine ⟨2 * (J - 1) + 2, by omega, σ5, hR5, hF4.trans hF5, by omega, by omega,
              Or.inl ⟨J - 1, by omega, rfl, x5, ?_, by rw [M5, M4]; exact hcond⟩⟩
            rw [FS5, show J - 1 + 1 = J by omega]
        · rw [cGt_eval hL hR4 (nv_lt n vN (by decide)) (nv_lt n sX (by decide)), x4, hx, hA4.N] at h
          exact absurd (hAP.alt J hJ) h
      · omega)
    (by
      rintro mm' acc v ⟨σ', hR', hF', hacc, hv, hph⟩ hcond
      have hA' := hA.frame hF'
      rw [cGt_eval hL hR' (nv_lt n sM (by decide)) (nv_lt n vZ (by decide)), hA'.Z] at hcond
      rcases hph with ⟨J, hJ, -, -, -, hM⟩ | ⟨J, hJ, -, -, -, hM⟩ | ⟨rfl, hFS, -⟩
      · omega
      · omega
      · exact ⟨by omega, σ', hR', hF', hFS⟩)
  refine (hloop (2 * m + 2) m3 7 ⟨σ3, hR3, hF3, by omega, le_rfl,
    Or.inl ⟨m, le_rfl, rfl, x3, FS3, by omega⟩⟩).mono ?_
  rintro m' k ⟨hk, σ', hR', hF', hFS⟩
  refine ⟨by omega, σ', hR', hF', ?_, ?_⟩
  · rw [hFS]; exact hfin.1
  · rw [hFS]; exact hfin.2

end Solver
end WSL
end

-- ===== from Solutions/WS/SpFlow1.lean =====
section
/-! # Flow rounds: one round (search, then augment or stop) -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Flow

/-- The visited marks of a failed search: a residual-closed set containing the sources and
avoiding the sinks' out-copies. -/
structure ClosedW (n : ℕ) (N : Net) (F : FState) (VS : ℕ → ℕ) : Prop where
  src : ∀ v < n, N.pa v → N.inH v → VS v = 1
  snk : ∀ v < n, N.pb v → VS (n + v) ≠ 1
  cl : ∀ x < 2 * n, VS x = 1 → ∀ y < 2 * n, Res N F (dec n x) (dec n y) → VS y = 1
  vH : ∀ v < n, VS v = 1 → N.inH v

theorem closed_of_bfs {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState}
    (hB : BInv n edge i σ0 σ) (h0 : σ.v sRCH = 0) (hqq : σ.v sQH = σ.v sQT) :
    ClosedW n (netOf n edge σ0 i) (FS σ0) (σ.a aVS) := by
  classical
  refine ⟨hB.src, bfs_nopb hB h0 hqq, bfs_closed hB h0 hqq, fun v hv hvs => ?_⟩
  rw [hB.vs v (by omega)] at hvs
  split_ifs at hvs with h
  · obtain ⟨k, hk, rfl⟩ := h
    have := hB.vH k hk; rwa [dec_lt hv] at this

def RowsOK (n : ℕ) (edge : Fin n → Fin n → Bool) (σ : AState) : Prop := ∀ u < n, RowOK n edge σ u

theorem RowsOK.congr {n : ℕ} {edge : Fin n → Fin n → Bool} {σ σ' : AState} (h : RowsOK n edge σ)
    (h1 : σ'.a aROW = σ.a aROW) (h2 : σ'.a aDEG = σ.a aDEG) (h3 : σ'.a aNB = σ.a aNB)
    (h4 : σ'.a aADJ = σ.a aADJ) : RowsOK n edge σ' := fun u hu =>
  ⟨by rw [h1]; exact (h u hu).row, by rw [h2]; exact (h u hu).deg,
   fun j hj => by rw [h3]; exact (h u hu).nb j hj, fun v hv => by rw [h4]; exact (h u hu).adj v hv⟩

def FlowArr (A : ℕ) : Prop := BArr A ∨ AugArr A
def RoundVar (x : ℕ) : Prop := BFSVar x ∨ AugVar x ∨ x = sK ∨ x = sFND ∨ x = sT3

theorem roundVar_sp (x : ℕ) (h : RoundVar x) : SpVar x := by
  rcases h with h | h | h | h | h
  · exact bfsVar_sp x h
  · rcases h with h | h | h | h | h | h | h <;> subst h <;> unfold SpVar <;> decide
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide
  · subst h; unfold SpVar; decide

/-- Fixed facts during the flow phase. -/
structure FCtx (n : ℕ) (edge : Fin n → Fin n → Bool) (i : ℕ) (σ : AState) : Prop where
  N : σ.v vN = n
  Z : σ.v vZ = 0
  ONE : σ.v vONE = 1
  ni : σ.v vNI = i
  rows : RowsOK n edge σ

theorem FCtx.frame {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ σ' : AState}
    (h : FCtx n edge i σ) {VP AP : ℕ → Prop} (hF : Frame VP AP σ σ') (hv : ∀ x, VP x → SpVar x)
    (ha : ∀ A, AP A → FlowArr A) : FCtx n edge i σ' := by
  have hv' : ∀ x, ¬ SpVar x → σ'.v x = σ.v x := fun x hx => hF.v x (fun h => hx (hv x h))
  have ha' : ∀ A, ¬ FlowArr A → σ'.a A = σ.a A := fun A hA => hF.a A (fun h => hA (ha A h))
  have nA : ∀ A, A < 22 → ¬ FlowArr A := by
    intro A hA h; rcases h with h | h
    · rcases h with h | h | h <;> subst h <;> revert hA <;> decide
    · rcases h with h | h | h <;> subst h <;> revert hA <;> decide
  exact ⟨by rw [hv' vN (by unfold SpVar; decide)]; exact h.N, by rw [hv' vZ (by unfold SpVar; decide)]; exact h.Z,
    by rw [hv' vONE (by unfold SpVar; decide)]; exact h.ONE, by rw [hv' vNI (by unfold SpVar; decide)]; exact h.ni,
    h.rows.congr (ha' _ (nA _ (by decide))) (ha' _ (nA _ (by decide))) (ha' _ (nA _ (by decide)))
      (ha' _ (nA _ (by decide)))⟩

def roundStmt (n : ℕ) : Stmt :=
  let L := layout n
  bfsStmt n ;; .ite (L.cGt sRCH vZ)
    (augStmt n ;; L.incv sK ;; .ite (L.cGt sK sCF) (L.setv sT3 0) .skip)
    (L.setv sFND 1 ;; L.setv sT3 0)

theorem frame_flowArr_lab {σ σ' : AState} {VP AP : ℕ → Prop} (hF : Frame VP AP σ σ')
    (ha : ∀ A, AP A → FlowArr A) : σ'.a aLAB = σ.a aLAB ∧ σ'.a aOWN = σ.a aOWN := by
  refine ⟨hF.a _ (fun h => ?_), hF.a _ (fun h => ?_)⟩ <;>
  · rcases ha _ h with h | h
    · rcases h with h | h | h <;> simp at h
    · rcases h with h | h | h <;> simp at h

def roundCost (n : ℕ) (edge : Fin n → Fin n → Bool) : ℕ := bfsCost n edge + 80 * n + 30

theorem runs_round {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} (σ : AState) (mm : Mem)
    (hR : Rel (layout n) σ mm) (hC : FCtx n edge i σ) (hFl : Flow.Inv n (netOf n edge σ i) (FS σ)) :
    Runs (roundStmt n) mm (fun m' k => k ≤ roundCost n edge ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame RoundVar FlowArr σ σ' ∧ Flow.Inv n (netOf n edge σ i) (FS σ') ∧
      ((σ'.v sFND = 1 ∧ σ'.v sT3 = 0 ∧ σ'.v sK = σ.v sK ∧ val n (FS σ') = val n (FS σ) ∧
          ClosedW n (netOf n edge σ i) (FS σ') (σ'.a aVS)) ∨
       (σ'.v sFND = σ.v sFND ∧ σ'.v sK = σ.v sK + 1 ∧ val n (FS σ') = val n (FS σ) + 1 ∧
          (σ.v sCF < σ.v sK + 1 → σ'.v sT3 = 0) ∧ (σ.v sK + 1 ≤ σ.v sCF → σ'.v sT3 = σ.v sT3)))) := by
  have hL := layout_wf n
  unfold roundStmt
  have hBC : BCtx n σ σ := ⟨hC.N, hC.Z, hC.ONE, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hG : GCtx n edge i σ := ⟨hC.rows, hC.ni, hFl⟩
  refine (runs_bfs σ mm hR hBC hG).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, hB1, hF1, hfin1⟩
  have hC1 : BCtx n σ σ1 := hBC.frame hF1 bfsVar_sp (fun A h => h)
  have hFS1 : FS σ1 = FS σ := by simp [FS, hC1.fv, hC1.prd, hC1.suc]
  have hF1' : Frame RoundVar FlowArr σ σ1 := hF1.mono (fun y h => Or.inl h) (fun A h => Or.inl h)
  refine Runs.ite (fun h => ?_) (fun h => ?_)
  · rw [cGt_eval hL hR1 (nv_lt n sRCH (by decide)) (nv_lt n vZ (by decide)), hC1.Z] at h
    have hr1 : σ1.v sRCH = 1 := by have := hB1.rch; omega
    refine (runs_aug σ1 m1 hR1 hB1 hC1 hr1 hFl).then ?_
    rintro m2 k2 ⟨hk2, σ2, hR2, hF2, hI2, hv2⟩
    have hF2' : Frame RoundVar FlowArr σ σ2 :=
      hF1'.trans (hF2.mono (fun y h => Or.inr (Or.inl h)) (fun A h => Or.inr h))
    have hC2 := hC.frame hF2' roundVar_sp (fun A h => h)
    refine (runs_incv hL hR2 (writable n sK (by decide) (by decide))).then ?_
    rintro m3 _ ⟨rfl, hR3⟩
    obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
    have hF3 : Frame RoundVar FlowArr σ σ3 := by rw [hσ3]; exact hF2'.setV _ _ (by simp [RoundVar])
    have nB : ∀ y, y = sK ∨ y = sFND ∨ y = sT3 ∨ y = sCF → ¬ BFSVar y ∧ ¬ AugVar y := by
      intro y hy
      rcases hy with h | h | h | h <;> subst h <;>
        exact ⟨by unfold BFSVar InitVar StepVar InVar OutVar RestVar ScanVar SBVarS; decide,
          by unfold AugVar; decide⟩
    have e2 : ∀ y, ¬ BFSVar y → ¬ AugVar y → σ2.v y = σ.v y := fun y h1 h2 => by
      rw [hF2.v y h2, hF1.v y h1]
    have K3 : σ3.v sK = σ.v sK + 1 := by
      rw [hσ3, upd_eq, e2 _ (nB _ (Or.inl rfl)).1 (nB _ (Or.inl rfl)).2]
    have hlab2 := frame_flowArr_lab hF2' (fun A h => h)
    have hnet2 : netOf n edge σ2 i = netOf n edge σ i := netOf_congr hlab2.2 hlab2.1
    have hval : val n (FS σ3) = val n (FS σ) + 1 := by rw [hσ3, fs_setV, hv2]
    have hI3 : Flow.Inv n (netOf n edge σ i) (FS σ3) := by rw [hσ3, fs_setV]; exact hI2
    refine Runs.ite (fun h' => ?_) (fun h' => ?_)
    · rw [cGt_eval hL hR3 (nv_lt n sK (by decide)) (nv_lt n sCF (by decide)), K3, hσ3,
        upd_ne (by decide), e2 _ (nB _ (Or.inr (Or.inr (Or.inr rfl)))).1
        (nB _ (Or.inr (Or.inr (Or.inr rfl)))).2] at h'
      refine (runs_setv hL hR3 (writable n sT3 (by decide) (by decide)) 0).mono ?_
      rintro m4 k ⟨rfl, hR4⟩
      refine ⟨by unfold roundCost; omega, _, hR4, hF3.setV _ _ (by simp [RoundVar]), by
        rw [fs_setV]; exact hI3, Or.inr ⟨?_, by rw [upd_ne (by decide), K3], by rw [fs_setV]; exact hval,
        fun _ => by rw [upd_eq], fun h'' => by omega⟩⟩
      rw [upd_ne (by decide), hσ3, upd_ne (by decide), e2 _ (nB _ (Or.inr (Or.inl rfl))).1
        (nB _ (Or.inr (Or.inl rfl))).2]
    · rw [cGt_eval hL hR3 (nv_lt n sK (by decide)) (nv_lt n sCF (by decide)), K3, hσ3,
        upd_ne (by decide), e2 _ (nB _ (Or.inr (Or.inr (Or.inr rfl)))).1
        (nB _ (Or.inr (Or.inr (Or.inr rfl)))).2] at h'
      refine Runs.skip ⟨by unfold roundCost; omega, σ3, hR3, hF3, hI3, Or.inr ⟨?_, K3, hval,
        fun h'' => by omega, fun _ => ?_⟩⟩
      · rw [hσ3, upd_ne (by decide), e2 _ (nB _ (Or.inr (Or.inl rfl))).1 (nB _ (Or.inr (Or.inl rfl))).2]
      · rw [hσ3, upd_ne (by decide), e2 _ (nB _ (Or.inr (Or.inr (Or.inl rfl)))).1
          (nB _ (Or.inr (Or.inr (Or.inl rfl)))).2]
  · rw [cGt_eval hL hR1 (nv_lt n sRCH (by decide)) (nv_lt n vZ (by decide)), hC1.Z] at h
    have hr0 : σ1.v sRCH = 0 := by omega
    have hcl := closed_of_bfs hB1 hr0 (hfin1 hr0)
    refine (runs_setv hL hR1 (writable n sFND (by decide) (by decide)) 1).then ?_
    rintro m2 _ ⟨rfl, hR2⟩
    refine (runs_setv hL hR2 (writable n sT3 (by decide) (by decide)) 0).mono ?_
    rintro m3 k ⟨rfl, hR3⟩
    refine ⟨by unfold roundCost; omega, _, hR3, (hF1'.setV _ _ (by simp [RoundVar])).setV _ _
      (by simp [RoundVar]), by simp only [fs_setV]; rw [hFS1]; exact hFl,
      Or.inl ⟨by rw [upd_ne (by decide), upd_eq], by rw [upd_eq], ?_, by simp only [fs_setV]; rw [hFS1],
        by simp only [fs_setV, AState.setV_a]; rw [hFS1]; exact hcl⟩⟩
    rw [upd_ne (by decide), upd_ne (by decide)]
    exact hF1.v sK (by unfold BFSVar InitVar StepVar InVar OutVar RestVar ScanVar SBVarS; decide)

end Solver
end WSL
end

-- ===== from Solutions/WS/SpFlow2.lean =====
section
/-! # Flow rounds: the loop -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Flow

def flowStmt (n : ℕ) : Stmt :=
  let L := layout n
  clrStmt n aFV vN ;; clrStmt n aPRD vN ;; clrStmt n aSUC vN ;;
  L.setv sK 0 ;; L.setv sFND 0 ;; L.setv sT3 1 ;; .loop (L.cGt sT3 vZ) (roundStmt n)

theorem zero_inv {n : ℕ} {N : Net} {F : FState} (h1 : ∀ v < n, F.fv v = 0) (h2 : ∀ v < n, F.pred v = 0)
    (h3 : ∀ v < n, F.succ v = 0) : Flow.Inv n N F ∧ val n F = 0 := by
  refine ⟨⟨fun v hv => by rw [h1 v hv]; omega, fun v hv => by rw [h1 v hv, h2 v hv]; simp,
    fun v hv => by rw [h1 v hv, h3 v hv]; simp, fun v hv => by rw [h2 v hv]; omega,
    fun v hv => by rw [h3 v hv]; omega, fun u hu v hv => by rw [h3 u hu, h2 v hv]; omega,
    fun v hv h => by rw [h2 v hv] at h; omega, fun v hv h => by rw [h3 v hv] at h; omega,
    fun v hv h => by rw [h1 v hv] at h; omega, fun u hu v hv h => by rw [h3 u hu] at h; omega⟩, ?_⟩
  unfold val
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv; rw [Finset.mem_range] at hv; rw [h2 v hv]; omega

def flowCost (n : ℕ) (edge : Fin n → Fin n → Bool) (c : ℕ) : ℕ := 15 * n + 20 + (c + 2) * (roundCost n edge + 2)

theorem runs_flow {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} (σ : AState) (mm : Mem)
    (hR : Rel (layout n) σ mm) (hC : FCtx n edge i σ) :
    Runs (flowStmt n) mm (fun m' k => k ≤ flowCost n edge (σ.v sCF) ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame RoundVar FlowArr σ σ' ∧ Flow.Inv n (netOf n edge σ i) (FS σ') ∧
      val n (FS σ') = σ'.v sK ∧
      ((σ'.v sFND = 1 ∧ σ'.v sK ≤ σ.v sCF ∧ ClosedW n (netOf n edge σ i) (FS σ') (σ'.a aVS)) ∨
       (σ'.v sFND = 0 ∧ σ'.v sK = σ.v sCF + 1))) := by
  have hL := layout_wf n
  set c := σ.v sCF with hc
  unfold flowStmt
  have nRV : ∀ y, y = sCF → ¬ RoundVar y := by
    intro y hy; subst hy
    unfold RoundVar BFSVar InitVar StepVar InVar OutVar RestVar ScanVar SBVarS AugVar; decide
  refine (runs_clr n aFV vN (by decide) σ mm hR hC.Z (by decide) (by decide)
    (by rw [hC.N, asize_hi n aFV (by decide) (by decide)]; omega)).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, hF1, hV1⟩
  have hF1' : Frame RoundVar FlowArr σ σ1 := hF1.mono (fun y h => by subst h; simp [RoundVar, BFSVar, InitVar])
    (fun A h => by subst h; simp [FlowArr, AugArr])
  have hC1 := hC.frame hF1' roundVar_sp (fun A h => h)
  refine (runs_clr n aPRD vN (by decide) σ1 m1 hR1 hC1.Z (by decide) (by decide)
    (by rw [hC1.N, asize_hi n aPRD (by decide) (by decide)]; omega)).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hF2, hV2⟩
  have hF2' : Frame RoundVar FlowArr σ σ2 := hF1'.trans (hF2.mono
    (fun y h => by subst h; simp [RoundVar, BFSVar, InitVar]) (fun A h => by subst h; simp [FlowArr, AugArr]))
  have hC2 := hC.frame hF2' roundVar_sp (fun A h => h)
  refine (runs_clr n aSUC vN (by decide) σ2 m2 hR2 hC2.Z (by decide) (by decide)
    (by rw [hC2.N, asize_hi n aSUC (by decide) (by decide)]; omega)).then ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, hF3, hV3⟩
  have hF3' : Frame RoundVar FlowArr σ σ3 := hF2'.trans (hF3.mono
    (fun y h => by subst h; simp [RoundVar, BFSVar, InitVar]) (fun A h => by subst h; simp [FlowArr, AugArr]))
  have hC3 := hC.frame hF3' roundVar_sp (fun A h => h)
  have z3 : Flow.Inv n (netOf n edge σ i) (FS σ3) ∧ val n (FS σ3) = 0 := by
    refine zero_inv (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · show σ3.a aFV v = 0
      rw [hF3.a aFV (by decide), hF2.a aFV (by decide), hV1 v, if_pos (by rw [hC.N]; exact hv)]
    · show σ3.a aPRD v = 0
      rw [hF3.a aPRD (by decide), hV2 v, if_pos (by rw [hC1.N]; exact hv)]
    · show σ3.a aSUC v = 0
      rw [hV3 v, if_pos (by rw [hC2.N]; exact hv)]
  refine (runs_setv hL hR3 (writable n sK (by decide) (by decide)) 0).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_setv hL hR4 (writable n sFND (by decide) (by decide)) 0).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  refine (runs_setv hL hR5 (writable n sT3 (by decide) (by decide)) 1).then ?_
  rintro m6 _ ⟨rfl, hR6⟩
  obtain ⟨σ6, hσ6, hR6⟩ := hR6.gen
  have hF6 : Frame RoundVar FlowArr σ σ6 := by
    rw [hσ6]; exact ((hF3'.setV _ _ (by simp [RoundVar])).setV _ _ (by simp [RoundVar])).setV _ _
      (by simp [RoundVar])
  set R := roundCost n edge + 2 with hRdef
  set I : Mem → ℕ → ℕ → Prop := fun mm' acc v => ∃ σ', Rel (layout n) σ' mm' ∧
    Frame RoundVar FlowArr σ σ' ∧ Flow.Inv n (netOf n edge σ i) (FS σ') ∧ val n (FS σ') = σ'.v sK ∧
    acc ≤ 15 * n + 12 + R * (c + 2 - v) ∧
    ((σ'.v sT3 = 1 ∧ σ'.v sFND = 0 ∧ σ'.v sK ≤ c ∧ v = c + 2 - σ'.v sK) ∨
     (σ'.v sT3 = 0 ∧ v = 0 ∧ ((σ'.v sFND = 1 ∧ σ'.v sK ≤ c ∧
        ClosedW n (netOf n edge σ i) (FS σ') (σ'.a aVS)) ∨ (σ'.v sFND = 0 ∧ σ'.v sK = c + 1))))
    with hIdef
  have hloop := Runs.loop' (c := (layout n).cGt sT3 vZ) (b := roundStmt n) I
    (Q := fun mm' k => k ≤ flowCost n edge c ∧ ∃ σ', Rel (layout n) σ' mm' ∧
      Frame RoundVar FlowArr σ σ' ∧ Flow.Inv n (netOf n edge σ i) (FS σ') ∧
      val n (FS σ') = σ'.v sK ∧
      ((σ'.v sFND = 1 ∧ σ'.v sK ≤ c ∧ ClosedW n (netOf n edge σ i) (FS σ') (σ'.a aVS)) ∨
       (σ'.v sFND = 0 ∧ σ'.v sK = c + 1)))
    (by
      rintro mm' acc v ⟨σ', hR', hF', hI', hval', hacc, hph⟩ hcond
      have hC' := hC.frame hF' roundVar_sp (fun A h => h)
      rw [cGt_eval hL hR' (nv_lt n sT3 (by decide)) (nv_lt n vZ (by decide)), hC'.Z] at hcond
      rcases hph with ⟨hT, hFND, hK, rfl⟩ | ⟨hT, -, -⟩
      swap; · omega
      have hlab := frame_flowArr_lab hF' (fun A h => h)
      have hnet : netOf n edge σ' i = netOf n edge σ i := netOf_congr hlab.2 hlab.1
      have hcf : σ'.v sCF = c := hF'.v sCF (nRV _ rfl)
      refine (runs_round σ' mm' hR' hC' (by rw [hnet]; exact hI')).mono ?_
      rintro m2 k2 ⟨hk2, σ2, hR2, hF2, hI2, hres⟩
      rw [hnet] at hI2 hres
      rcases hres with ⟨hF2n, hT2, hK2, hv2, hcl2⟩ | ⟨hF2n, hK2, hv2, hlt, hge⟩
      · refine ⟨0, by omega, σ2, hR2, hF'.trans hF2, hI2, by rw [hv2, hK2, hval'], ?_,
          Or.inr ⟨hT2, rfl, Or.inl ⟨hF2n, by omega, hcl2⟩⟩⟩
        have : R * (c + 2 - (c + 2 - σ'.v sK)) + R ≤ R * (c + 2 - 0) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      · rw [hcf] at hlt hge
        rcases Nat.lt_or_ge c (σ'.v sK + 1) with h' | h'
        · refine ⟨0, by omega, σ2, hR2, hF'.trans hF2, hI2, by rw [hv2, hK2, hval'], ?_,
            Or.inr ⟨hlt h', rfl, Or.inr ⟨by rw [hF2n, hFND], by omega⟩⟩⟩
          have : R * (c + 2 - (c + 2 - σ'.v sK)) + R ≤ R * (c + 2 - 0) := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          omega
        · refine ⟨c + 2 - σ2.v sK, by omega, σ2, hR2, hF'.trans hF2, hI2, by rw [hv2, hK2, hval'], ?_,
            Or.inl ⟨by rw [hge h', hT], by rw [hF2n, hFND], by omega, rfl⟩⟩
          have : R * (c + 2 - (c + 2 - σ'.v sK)) + R ≤ R * (c + 2 - (c + 2 - σ2.v sK)) := by
            rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
          omega)
    (by
      rintro mm' acc v ⟨σ', hR', hF', hI', hval', hacc, hph⟩ hcond
      have hC' := hC.frame hF' roundVar_sp (fun A h => h)
      rw [cGt_eval hL hR' (nv_lt n sT3 (by decide)) (nv_lt n vZ (by decide)), hC'.Z] at hcond
      rcases hph with ⟨hT, -⟩ | ⟨-, rfl, hres⟩
      · omega
      · refine ⟨?_, σ', hR', hF', hI', hval', hres⟩
        unfold flowCost
        have : R * (c + 2 - 0) = (c + 2) * (roundCost n edge + 2) := by
          rw [Nat.sub_zero, Nat.mul_comm, hRdef]
        omega)
  have K6 : σ6.v sK = 0 := by rw [hσ6, upd_ne (by decide), upd_ne (by decide), upd_eq]
  have FS6 : FS σ6 = FS σ3 := by rw [hσ6]; rfl
  have hcost : k1 + k2 + k3 + 3 ≤ 15 * n + 12 + R * (c + 2 - (c + 2)) := by
    have := hC.N; have := hC1.N; have := hC2.N
    rw [Nat.sub_self, Nat.mul_zero]; omega
  refine (hloop (c + 2) m6 (k1 + k2 + k3 + 3) ⟨σ6, hR6, hF6, by rw [FS6]; exact z3.1,
    by rw [FS6, z3.2, K6], hcost,
    Or.inl ⟨by rw [hσ6, upd_eq], by rw [hσ6, upd_ne (by decide), upd_eq], by omega,
      by rw [K6, Nat.sub_zero]⟩⟩).mono ?_
  · rintro m' k ⟨hk, h⟩
    exact ⟨by omega, h⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpSplit0.lean =====
section
/-! # Split: powers of two and bit decoding of a subset index -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Bits

abbrev aMA : ℕ := 29
abbrev aMB : ℕ := 30
abbrev aPW : ℕ := 31
abbrev sGOT : ℕ := 93
abbrev sDK : ℕ := 94
abbrev sDR : ℕ := 95
abbrev sDV : ℕ := 96
abbrev sDP : ℕ := 97

/-- `PW[k] := 2^k` for `k ≤ s`. -/
def pwStmt (n : ℕ) : Stmt :=
  let L := layout n
  L.seta aPW vZ vONE ;;
  L.forUpA sDK sS (L.geta sDP aPW sDK ;; L.addv sDP sDP sDP ;; L.addv sDV sDK vONE ;; L.seta aPW sDV sDP)

def PwVar (x : ℕ) : Prop := x = sDK ∨ x = sDP ∨ x = sDV

theorem runs_pw {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hONE : σ.v vONE = 1) (hs : σ.v sS ≤ n) :
    Runs (pwStmt n) m (fun m' k => k ≤ 10 * σ.v sS + 4 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame PwVar (fun A => A = aPW) σ σ' ∧ ∀ k ≤ σ.v sS, σ'.a aPW k = 2 ^ k) := by
  have hL := layout_wf n
  unfold pwStmt
  refine (runs_seta hL hR (arr_lt n aPW (by decide)) (nv_lt n vZ (by decide)) (nv_lt n vONE (by decide))
    (by rw [asize_hi n aPW (by decide) (by decide), hZ]; omega)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  set σ1 := σ.setA aPW (σ.v vZ) (σ.v vONE) with hσ1
  have hF1 : Frame PwVar (fun A => A = aPW) σ σ1 := (Frame.refl σ).setA _ _ _ rfl
  set s := σ.v sS
  have := runs_forUpA hL sDK sS
    ((layout n).geta sDP aPW sDK ;; (layout n).addv sDP sDP sDP ;; (layout n).addv sDV sDK vONE ;;
      (layout n).seta aPW sDV sDP)
    (fun j σ' acc => acc ≤ 1 + 10 * j ∧ Frame PwVar (fun A => A = aPW) σ σ' ∧
      ∀ k ≤ j, σ'.a aPW k = 2 ^ k)
    (fun m' acc => acc ≤ 10 * s + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame PwVar (fun A => A = aPW) σ σ' ∧ ∀ k ≤ s, σ'.a aPW k = 2 ^ k)
    s (writable n sDK (by decide) (by decide)) (nv_lt n sS (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3⟩ => ⟨h1, h2.setV _ _ (Or.inl rfl), h3⟩)
    (by
      intro j σ' m' acc hj hR' hjv hsv ⟨h1, h2, h3⟩
      refine (runs_geta hL hR' (writable n sDP (by decide) (by decide)) (arr_lt n aPW (by decide))
        (nv_lt n sDK (by decide)) (by rw [asize_hi n aPW (by decide) (by decide), hjv]; omega)).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      refine (runs_addv hL hR2 (writable n sDP (by decide) (by decide)) (nv_lt n sDP (by decide))
        (nv_lt n sDP (by decide))).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      refine (runs_addv hL hR3 (writable n sDV (by decide) (by decide)) (nv_lt n sDK (by decide))
        (nv_lt n vONE (by decide))).then ?_
      rintro m4 _ ⟨rfl, hR4⟩
      obtain ⟨σ4, hσ4, hR4⟩ := hR4.gen
      have hone : σ'.v vONE = 1 := by rw [h2.v vONE (by unfold PwVar; decide)]; exact hONE
      have d4 : σ4.v sDV = j + 1 := by
        rw [hσ4, upd_eq, upd_ne (by decide), upd_ne (by decide), upd_ne (by decide),
          upd_ne (by decide), hjv, hone]
      have p4 : σ4.v sDP = 2 ^ (j + 1) := by
        rw [hσ4, upd_ne (by decide), upd_eq, upd_eq]
        rw [hjv, h3 j le_rfl, pow_succ]; ring
      have k4 : σ4.v sDK = j := by
        rw [hσ4, upd_ne (by decide), upd_ne (by decide), upd_ne (by decide), hjv]
      have s4 : σ4.v sS = s := by
        rw [hσ4, upd_ne (by decide), upd_ne (by decide), upd_ne (by decide), hsv]
      have a4 : σ4.a = σ'.a := by rw [hσ4]; rfl
      have hF4 : Frame PwVar (fun A => A = aPW) σ σ4 := by
        rw [hσ4]; exact ((h2.setV _ _ (Or.inr (Or.inl rfl))).setV _ _ (Or.inr (Or.inl rfl))).setV _ _
          (Or.inr (Or.inr rfl))
      refine (runs_seta hL hR4 (arr_lt n aPW (by decide)) (nv_lt n sDV (by decide))
        (nv_lt n sDP (by decide)) (by rw [asize_hi n aPW (by decide) (by decide), d4]; omega)).mono ?_
      rintro m5 k ⟨rfl, hR5⟩
      refine ⟨_, hR5, k4, s4, by omega, hF4.setA _ _ _ rfl, fun k hk => ?_⟩
      simp only [AState.setA_a, Function.update_self, d4, p4, a4]
      rcases Nat.lt_or_ge k (j + 1) with h | h
      · rw [Function.update_of_ne (by omega)]; exact h3 k (by omega)
      · obtain rfl : k = j + 1 := by omega
        simp)
    (fun σ' m' acc hR' _ _ ⟨h1, h2, h3⟩ => ⟨by omega, σ', hR', h2, h3⟩)
    σ1 m1 0 hR1 rfl ⟨by omega, hF1, fun k hk => by
      obtain rfl : k = 0 := by omega
      simp [σ1, hZ, hONE]⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

/-- Decode the bits of `t` over the list `S = heap[SB, SB+s)`: `A[S[k]] := 1` when bit `k` is set. -/
def decStmt (n A t : ℕ) : Stmt :=
  let L := layout n
  L.addv sDR vZ t ;; L.addv sDK vZ sS ;;
  .loop (L.cGt sDK vZ) (L.decv sDK ;; L.geta sDP aPW sDK ;;
    .ite (L.cLe sDP sDR) (L.subv sDR sDR sDP ;; L.addv sDV sSB sDK ;; L.geth sDV sDV ;; L.seta A sDV vONE)
      .skip)

def DecVar (x : ℕ) : Prop := x = sDK ∨ x = sDP ∨ x = sDR ∨ x = sDV

/-- The bits of `t` selecting entries of the list `l` from position `K` on. -/
def bitsFrom (l : List ℕ) (t K x : ℕ) : Prop := ∃ k < l.length, K ≤ k ∧ l.getD k 0 = x ∧ t.testBit k = true

instance (l : List ℕ) (t K x : ℕ) : Decidable (bitsFrom l t K x) := by unfold bitsFrom; infer_instance

theorem bitsFrom_pred (l : List ℕ) (t k x : ℕ) (hk : k < l.length) :
    bitsFrom l t k x ↔ bitsFrom l t (k + 1) x ∨ (l.getD k 0 = x ∧ t.testBit k = true) := by
  constructor
  · rintro ⟨k', h1, h2, h3, h4⟩
    rcases Nat.lt_or_ge k k' with h | h
    · exact Or.inl ⟨k', h1, h, h3, h4⟩
    · obtain rfl : k' = k := by omega
      exact Or.inr ⟨h3, h4⟩
  · rintro (⟨k', h1, h2, h3, h4⟩ | ⟨h3, h4⟩)
    · exact ⟨k', h1, by omega, h3, h4⟩
    · exact ⟨k, hk, le_rfl, h3, h4⟩

theorem runs_dec {n : ℕ} (A t : ℕ) (hA1 : 22 ≤ A) (hA2 : A < 40) (hApw : A ≠ aPW) (ht : t < 101)
    (htd : ¬ DecVar t) (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hONE : σ.v vONE = 1) (hpw : ∀ k ≤ σ.v sS, σ.a aPW k = 2 ^ k)
    (hl : VList n (heapList σ (σ.v sSB) (σ.v sS))) (htl : σ.v t < 2 ^ σ.v sS) :
    Runs (decStmt n A t) m (fun m' k => k ≤ 14 * σ.v sS + 6 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame DecVar (fun B => B = A) σ σ' ∧
      ∀ x, σ'.a A x = if bitsFrom (heapList σ (σ.v sSB) (σ.v sS)) (σ.v t) 0 x then 1 else σ.a A x) := by
  have hL := layout_wf n
  set l := heapList σ (σ.v sSB) (σ.v sS)
  set s := σ.v sS
  set tv := σ.v t
  have hlen : l.length = s := heapList_length _ _ _
  have hsn : s ≤ n := hlen ▸ hl.length_le
  unfold decStmt
  refine (runs_addv hL hR (writable n sDR (by decide) (by decide)) (nv_lt n vZ (by decide))
    (nv_lt n t ht)).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_addv hL hR1 (writable n sDK (by decide) (by decide)) (nv_lt n vZ (by decide))
    (nv_lt n sS (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
  have hF2 : Frame DecVar (fun B => B = A) σ σ2 := by
    rw [hσ2]; exact (Frame.of_setV _ _ (by simp [DecVar])).setV _ _ (by simp [DecVar])
  have k2 : σ2.v sDK = s := by
    rw [hσ2, upd_eq, upd_ne (by decide), upd_ne (by decide), hZ]; simp [s]
  have r2 : σ2.v sDR = tv % 2 ^ s := by
    rw [hσ2, upd_ne (by decide), upd_eq, hZ, Nat.zero_add, Nat.mod_eq_of_lt htl]
  have := Runs.loop' (c := (layout n).cGt sDK vZ) (b := (layout n).decv sDK ;;
      (layout n).geta sDP aPW sDK ;;
      .ite ((layout n).cLe sDP sDR) ((layout n).subv sDR sDR sDP ;; (layout n).addv sDV sSB sDK ;;
        (layout n).geth sDV sDV ;; (layout n).seta A sDV vONE) .skip)
    (fun m' a K => ∃ σ', Rel (layout n) σ' m' ∧ σ'.v sDK = K ∧ K ≤ s ∧ σ'.v sDR = tv % 2 ^ K ∧
      Frame DecVar (fun B => B = A) σ σ' ∧
      (∀ x, σ'.a A x = if bitsFrom l tv K x then 1 else σ.a A x) ∧ a ≤ 4 + 14 * (s - K))
    (Q := fun m' a => a ≤ 14 * s + 6 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame DecVar (fun B => B = A) σ σ' ∧ ∀ x, σ'.a A x = if bitsFrom l tv 0 x then 1 else σ.a A x)
    (by
      rintro m' a K ⟨σ', hR', hK, hKs, hRr, hF', hM', ha⟩ hc
      have nZ : ¬ DecVar vZ := by unfold DecVar; decide
      rw [cGt_eval hL hR' (nv_lt n sDK (by decide)) (nv_lt n vZ (by decide)), hF'.v vZ nZ, hZ, hK] at hc
      obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
      have hkl : k < l.length := by omega
      have hvk : l.getD k 0 < n := hl.2 _ (by rw [List.getD_eq_getElem _ _ hkl]; exact List.getElem_mem hkl)
      have hlk : l.getD k 0 = σ.h (σ.v sSB + k) := heapList_getD σ _ _ k (by omega)
      refine (runs_decv hL hR' (writable n sDK (by decide) (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_geta hL hR1 (writable n sDP (by decide) (by decide)) (arr_lt n aPW (by decide))
        (nv_lt n sDK (by decide)) (by rw [asize_hi n aPW (by decide) (by decide), upd_eq, hK]; omega)).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
      have hpw' : ∀ k' ≤ s, σ'.a aPW k' = 2 ^ k' := by
        rw [hF'.a aPW (fun h => hApw h.symm)]; exact hpw
      have h2P : σ2.v sDP = 2 ^ k := by
        rw [hσ2, upd_eq, AState.setV_a, upd_eq, hK, Nat.add_sub_cancel, hpw' k (by omega)]
      have h2R : σ2.v sDR = tv % 2 ^ (k + 1) := by rw [hσ2, upd_ne (by decide), upd_ne (by decide), hRr]
      have h2K : σ2.v sDK = k := by rw [hσ2, upd_ne (by decide), upd_eq, hK, Nat.add_sub_cancel]
      have hF2 : Frame DecVar (fun B => B = A) σ σ2 := by
        rw [hσ2]; exact (hF'.setV _ _ (Or.inl rfl)).setV _ _ (Or.inr (Or.inl rfl))
      have a2 : σ2.a = σ'.a := by rw [hσ2]; rfl
      obtain ⟨hstep1, hstep2⟩ := decode_step tv k
      refine Runs.ite (fun hc2 => ?_) (fun hc2 => ?_)
      · rw [cLe_eval hL hR2 (nv_lt n sDP (by decide)) (nv_lt n sDR (by decide)), h2P, h2R, hstep1] at hc2
        refine (runs_subv hL hR2 (writable n sDR (by decide) (by decide)) (nv_lt n sDR (by decide))
          (nv_lt n sDP (by decide))).then ?_
        rintro m3 _ ⟨rfl, hR3⟩
        refine (runs_addv hL hR3 (writable n sDV (by decide) (by decide)) (nv_lt n sSB (by decide))
          (nv_lt n sDK (by decide))).then ?_
        rintro m4 _ ⟨rfl, hR4⟩
        refine (runs_geth hL hR4 (writable n sDV (by decide) (by decide)) (nv_lt n sDV (by decide))).then ?_
        rintro m5 _ ⟨rfl, hR5⟩
        obtain ⟨σ5, hσ5, hR5⟩ := hR5.gen
        have hSB : σ2.v sSB = σ.v sSB := hF2.v sSB (by unfold DecVar; decide)
        have hh2 : σ2.h = σ.h := hF2.h
        have h5V : σ5.v sDV = l.getD k 0 := by
          rw [hσ5, upd_eq]; simp only [AState.setV_h]
          rw [upd_eq, upd_ne (by decide), upd_ne (by decide), hSB, h2K, hh2, hlk]
        have h5K : σ5.v sDK = k := by
          rw [hσ5, upd_ne (by decide), upd_ne (by decide), upd_ne (by decide), h2K]
        have h5R : σ5.v sDR = tv % 2 ^ k := by
          rw [hσ5, upd_ne (by decide), upd_ne (by decide), upd_eq, h2R, h2P]
          have := hstep2; rw [if_pos hc2] at this; exact this
        have hone : σ5.v vONE = 1 := by
          rw [hσ5, upd_ne (by decide), upd_ne (by decide), upd_ne (by decide),
            hF2.v vONE (by unfold DecVar; decide)]; exact hONE
        have ha5 : σ5.a A = σ'.a A := by rw [hσ5, ← a2]; rfl
        have hF5 : Frame DecVar (fun B => B = A) σ σ5 := by
          rw [hσ5]
          exact ((hF2.setV _ _ (Or.inr (Or.inr (Or.inl rfl)))).setV _ _ (Or.inr (Or.inr (Or.inr rfl)))).setV _ _
            (Or.inr (Or.inr (Or.inr rfl)))
        refine (runs_seta hL hR5 (arr_lt n A hA2) (nv_lt n sDV (by decide))
          (nv_lt n vONE (by decide)) (by rw [asize_hi n A hA1 hA2, h5V]; omega)).mono ?_
        rintro m6 _ ⟨rfl, hR6⟩
        refine ⟨k, by omega, _, hR6, by simp only [AState.setA_v]; exact h5K, by omega,
          by simp only [AState.setA_v]; exact h5R, hF5.setA _ _ _ rfl, fun x => ?_, by omega⟩
        simp only [AState.setA_a, Function.update_self, h5V, hone, ha5]
        by_cases hx : x = l.getD k 0
        · subst hx; rw [Function.update_self, if_pos ((bitsFrom_pred l tv k _ hkl).2 (Or.inr ⟨rfl, hc2⟩))]
        · rw [Function.update_of_ne hx, hM' x]
          have : bitsFrom l tv k x ↔ bitsFrom l tv (k + 1) x := by
            rw [bitsFrom_pred l tv k x hkl]
            exact ⟨fun h => h.resolve_right (fun h' => hx h'.1.symm), Or.inl⟩
          simp only [this]
      · rw [cLe_eval hL hR2 (nv_lt n sDP (by decide)) (nv_lt n sDR (by decide)), h2P, h2R, hstep1] at hc2
        refine Runs.skip ⟨k, by omega, σ2, hR2, h2K, by omega, ?_, hF2, fun x => ?_, by omega⟩
        · rw [h2R]; have := hstep2; rw [if_neg hc2, Nat.sub_zero] at this; exact this
        · rw [a2, hM' x]
          have : bitsFrom l tv k x ↔ bitsFrom l tv (k + 1) x := by
            rw [bitsFrom_pred l tv k x hkl]
            exact ⟨fun h => h.resolve_right (fun h' => hc2 h'.2), Or.inl⟩
          simp only [this])
    (by
      rintro m' a K ⟨σ', hR', hK, hKs, hRr, hF', hM', ha⟩ hc
      rw [cGt_eval hL hR' (nv_lt n sDK (by decide)) (nv_lt n vZ (by decide)),
        hF'.v vZ (by unfold DecVar; decide), hZ, hK] at hc
      obtain rfl : K = 0 := by omega
      exact ⟨by omega, σ', hR', hF', hM'⟩)
    s m2 4 ⟨σ2, hR2, k2, le_rfl, r2, hF2, fun x => by
      rw [if_neg (fun ⟨k, h1, h2, _⟩ => by omega)]; rw [hσ2]; rfl, by omega⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpSplit1.lean =====
section
/-! # Split: assigning labels from the two decoded masks -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys

def labOf (MA MB : ℕ → ℕ) (x : ℕ) : ℕ := if MA x ≠ 0 then 1 else if MB x ≠ 0 then 2 else 3

def labBody (n : ℕ) : Stmt :=
  let L := layout n
  L.addv sDV sSB sDK ;; L.geth sDV sDV ;; L.geta sDR aMA sDV ;;
  .ite (L.cGt sDR vZ) (L.setv sDP 1 ;; L.incv sNA)
    (L.geta sDR aMB sDV ;; .ite (L.cGt sDR vZ) (L.setv sDP 2 ;; L.incv sNB) (L.setv sDP 3 ;; L.incv sNX)) ;;
  L.seta aLAB sDV sDP ;; L.seta aMA sDV vZ ;; L.seta aMB sDV vZ

def labScan (n : ℕ) : Stmt :=
  let L := layout n
  L.setv sNA 0 ;; L.setv sNB 0 ;; L.setv sNX 0 ;; L.forUpA sDK sS (labBody n)

def LabVar (x : ℕ) : Prop := x = sDK ∨ x = sDV ∨ x = sDR ∨ x = sDP ∨ x = sNA ∨ x = sNB ∨ x = sNX
def LabArr (A : ℕ) : Prop := A = aLAB ∨ A = aMA ∨ A = aMB

/-- One step: the branch on the masks. -/
theorem runs_labBranch {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hv : σ.v sDV < n) :
    Runs (.ite ((layout n).cGt sDR vZ) ((layout n).setv sDP 1 ;; (layout n).incv sNA)
      ((layout n).geta sDR aMB sDV ;; .ite ((layout n).cGt sDR vZ) ((layout n).setv sDP 2 ;;
        (layout n).incv sNB) ((layout n).setv sDP 3 ;; (layout n).incv sNX))) m
      (fun m' k => k ≤ 9 ∧ ∃ σ', Rel (layout n) σ' m' ∧ Frame LabVar (fun _ => False) σ σ' ∧
        σ'.v sDV = σ.v sDV ∧ σ'.v sDK = σ.v sDK ∧
        σ'.v sDP = labOf (fun _ => σ.v sDR) (σ.a aMB) (σ.v sDV) ∧
        σ'.v sNA = σ.v sNA + (if σ'.v sDP = 1 then 1 else 0) ∧
        σ'.v sNB = σ.v sNB + (if σ'.v sDP = 2 then 1 else 0) ∧
        σ'.v sNX = σ.v sNX + (if σ'.v sDP = 3 then 1 else 0)) := by
  have hL := layout_wf n
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR (nv_lt n sDR (by decide)) (nv_lt n vZ (by decide)), hZ] at hc
    refine (runs_setv hL hR (writable n sDP (by decide) (by decide)) 1).then ?_
    rintro m1 _ ⟨rfl, hR1⟩
    refine (runs_incv hL hR1 (writable n sNA (by decide) (by decide))).mono ?_
    rintro m2 k ⟨rfl, hR2⟩
    refine ⟨by omega, _, hR2, ((Frame.refl σ).setV _ _ (by simp [LabVar])).setV _ _ (by simp [LabVar]),
      by simp [Function.update_apply], by simp [Function.update_apply], ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, labOf]; omega
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
  · rw [cGt_eval hL hR (nv_lt n sDR (by decide)) (nv_lt n vZ (by decide)), hZ] at hc
    refine (runs_geta hL hR (writable n sDR (by decide) (by decide)) (arr_lt n aMB (by decide))
      (nv_lt n sDV (by decide)) (by rw [asize_hi n aMB (by decide) (by decide)]; omega)).then ?_
    rintro m1 _ ⟨rfl, hR1⟩
    refine Runs.ite (fun hc' => ?_) (fun hc' => ?_)
    · rw [cGt_eval hL hR1 (nv_lt n sDR (by decide)) (nv_lt n vZ (by decide)), upd_eq,
        upd_ne (by decide), hZ] at hc'
      refine (runs_setv hL hR1 (writable n sDP (by decide) (by decide)) 2).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      refine (runs_incv hL hR2 (writable n sNB (by decide) (by decide))).mono ?_
      rintro m3 k ⟨rfl, hR3⟩
      refine ⟨by omega, _, hR3, (((Frame.refl σ).setV _ _ (by simp [LabVar])).setV _ _
        (by simp [LabVar])).setV _ _ (by simp [LabVar]),
        by simp [Function.update_apply], by simp [Function.update_apply], ?_, ?_, ?_, ?_⟩
      · have h0 : σ.v sDR = 0 := by omega
        have h1 : σ.a aMB (σ.v sDV) ≠ 0 := by omega
        simp [labOf, h0, h1]
      · simp [Function.update_apply]
      · simp [Function.update_apply]
      · simp [Function.update_apply]
    · rw [cGt_eval hL hR1 (nv_lt n sDR (by decide)) (nv_lt n vZ (by decide)), upd_eq,
        upd_ne (by decide), hZ] at hc'
      refine (runs_setv hL hR1 (writable n sDP (by decide) (by decide)) 3).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      refine (runs_incv hL hR2 (writable n sNX (by decide) (by decide))).mono ?_
      rintro m3 k ⟨rfl, hR3⟩
      refine ⟨by omega, _, hR3, (((Frame.refl σ).setV _ _ (by simp [LabVar])).setV _ _
        (by simp [LabVar])).setV _ _ (by simp [LabVar]),
        by simp [Function.update_apply], by simp [Function.update_apply], ?_, ?_, ?_, ?_⟩
      · have h0 : σ.v sDR = 0 := by omega
        have h1 : σ.a aMB (σ.v sDV) = 0 := by omega
        simp [labOf, h0, h1]
      · simp [Function.update_apply]
      · simp [Function.update_apply]
      · simp [Function.update_apply]

theorem take_succ_eq {l : List ℕ} {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [l.getD j 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, List.getD_eq_getElem _ _ hj]; rfl

theorem not_mem_take_of_nodup {l : List ℕ} (hl : l.Nodup) {j : ℕ} (hj : j < l.length) :
    l.getD j 0 ∉ l.take j := by
  intro h
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem h
  rw [List.length_take] at hi
  rw [List.getElem_take, List.getD_eq_getElem _ _ hj] at hie
  have := (List.Nodup.getElem_inj_iff hl).1 hie
  omega

theorem runs_labScan {n : ℕ} (σ : AState) (m : Mem) (hR : Rel (layout n) σ m) (hZ : σ.v vZ = 0)
    (hl : VList n (heapList σ (σ.v sSB) (σ.v sS))) :
    Runs (labScan n) m (fun m' k => k ≤ 25 * σ.v sS + 6 ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame LabVar LabArr σ σ' ∧
      (∀ x, σ'.a aLAB x = if x ∈ heapList σ (σ.v sSB) (σ.v sS) then labOf (σ.a aMA) (σ.a aMB) x
        else σ.a aLAB x) ∧
      (∀ x, σ'.a aMA x = if x ∈ heapList σ (σ.v sSB) (σ.v sS) then 0 else σ.a aMA x) ∧
      (∀ x, σ'.a aMB x = if x ∈ heapList σ (σ.v sSB) (σ.v sS) then 0 else σ.a aMB x) ∧
      σ'.v sNA = (heapList σ (σ.v sSB) (σ.v sS)).countP (fun x => labOf (σ.a aMA) (σ.a aMB) x = 1) ∧
      σ'.v sNB = (heapList σ (σ.v sSB) (σ.v sS)).countP (fun x => labOf (σ.a aMA) (σ.a aMB) x = 2) ∧
      σ'.v sNX = (heapList σ (σ.v sSB) (σ.v sS)).countP (fun x => labOf (σ.a aMA) (σ.a aMB) x = 3)) := by
  have hL := layout_wf n
  set l := heapList σ (σ.v sSB) (σ.v sS)
  set s := σ.v sS
  have hlen : l.length = s := heapList_length _ _ _
  set MA := σ.a aMA
  set MB := σ.a aMB
  set LB := σ.a aLAB
  unfold labScan
  refine (runs_setv hL hR (writable n sNA (by decide) (by decide)) 0).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_setv hL hR1 (writable n sNB (by decide) (by decide)) 0).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_setv hL hR2 (writable n sNX (by decide) (by decide)) 0).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
  have hF3 : Frame LabVar LabArr σ σ3 := by
    rw [hσ3]; exact ((Frame.of_setV _ _ (by simp [LabVar])).setV _ _ (by simp [LabVar])).setV _ _
      (by simp [LabVar])
  have nS : ¬ LabVar sS := by unfold LabVar; decide
  have nSB : ¬ LabVar sSB := by unfold LabVar; decide
  have nZ : ¬ LabVar vZ := by unfold LabVar; decide
  have := runs_forUpA hL sDK sS (labBody n)
    (fun j σ' acc => acc ≤ 1 + 25 * j ∧ Frame LabVar LabArr σ σ' ∧
      (∀ x, σ'.a aLAB x = if x ∈ l.take j then labOf MA MB x else LB x) ∧
      (∀ x, σ'.a aMA x = if x ∈ l.take j then 0 else MA x) ∧
      (∀ x, σ'.a aMB x = if x ∈ l.take j then 0 else MB x) ∧
      σ'.v sNA = (l.take j).countP (fun x => labOf MA MB x = 1) ∧
      σ'.v sNB = (l.take j).countP (fun x => labOf MA MB x = 2) ∧
      σ'.v sNX = (l.take j).countP (fun x => labOf MA MB x = 3))
    (fun m' acc => acc ≤ 25 * s + 2 ∧ ∃ σ', Rel (layout n) σ' m' ∧ Frame LabVar LabArr σ σ' ∧
      (∀ x, σ'.a aLAB x = if x ∈ l then labOf MA MB x else LB x) ∧
      (∀ x, σ'.a aMA x = if x ∈ l then 0 else MA x) ∧
      (∀ x, σ'.a aMB x = if x ∈ l then 0 else MB x) ∧
      σ'.v sNA = l.countP (fun x => labOf MA MB x = 1) ∧
      σ'.v sNB = l.countP (fun x => labOf MA MB x = 2) ∧
      σ'.v sNX = l.countP (fun x => labOf MA MB x = 3))
    s (writable n sDK (by decide) (by decide)) (nv_lt n sS (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2.setV _ _ (Or.inl rfl), h3, h4, h5,
      by rw [upd_ne (by decide)]; exact h6, by rw [upd_ne (by decide)]; exact h7,
      by rw [upd_ne (by decide)]; exact h8⟩)
    (by
      intro j σ' m' acc hj hR' hjv hsv ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      have hjl : j < l.length := by omega
      have hv : l.getD j 0 < n := hl.2 _ (by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl)
      have hvj := not_mem_take_of_nodup hl.1 hjl
      have hlj : l.getD j 0 = σ.h (σ.v sSB + j) := heapList_getD σ _ _ j (by omega)
      set v := l.getD j 0 with hvdef
      unfold labBody
      refine (runs_addv hL hR' (writable n sDV (by decide) (by decide)) (nv_lt n sSB (by decide))
        (nv_lt n sDK (by decide))).then ?_
      rintro m1 _ ⟨rfl, hR1⟩
      refine (runs_geth hL hR1 (writable n sDV (by decide) (by decide)) (nv_lt n sDV (by decide))).then ?_
      rintro m2 _ ⟨rfl, hR2⟩
      obtain ⟨σ2, hσ2, hR2⟩ := hR2.gen
      have v2 : σ2.v sDV = v := by
        rw [hσ2, upd_eq]; simp only [AState.setV_h]; rw [upd_eq, h2.h, h2.v sSB nSB, hjv, ← hlj]
      have hF2 : Frame LabVar LabArr σ σ2 := by
        rw [hσ2]; exact (h2.setV _ _ (by simp [LabVar])).setV _ _ (by simp [LabVar])
      have a2 : σ2.a = σ'.a := by rw [hσ2]; rfl
      refine (runs_geta hL hR2 (writable n sDR (by decide) (by decide)) (arr_lt n aMA (by decide))
        (nv_lt n sDV (by decide)) (by rw [asize_hi n aMA (by decide) (by decide), v2]; omega)).then ?_
      rintro m3 _ ⟨rfl, hR3⟩
      obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
      have hF3 : Frame LabVar LabArr σ σ3 := by rw [hσ3]; exact hF2.setV _ _ (by simp [LabVar])
      have r3 : σ3.v sDR = MA v := by rw [hσ3, upd_eq, v2, a2, h4 v, if_neg hvj]
      have v3 : σ3.v sDV = v := by rw [hσ3, upd_ne (by decide), v2]
      have a3 : σ3.a = σ'.a := by rw [hσ3, ← a2]; rfl
      refine (runs_labBranch σ3 m3 hR3 (by rw [hF3.v vZ nZ]; exact hZ) (by rw [v3]; exact hv)).then ?_
      rintro m4 k4 ⟨hk4, σ4, hR4, hF4', v4, k4', p4, na4, nb4, nx4⟩
      have hF4 : Frame LabVar LabArr σ σ4 := hF3.trans (hF4'.mono (fun y h => h) (fun A h => h.elim))
      have a4 : σ4.a = σ'.a := by rw [← a3]; exact funext fun A => hF4'.a A id
      have p4' : σ4.v sDP = labOf MA MB v := by
        rw [p4, r3, v3, a3]
        unfold labOf; rw [h5 v, if_neg hvj]
      have e34 : ∀ y, ¬ LabVar y → σ4.v y = σ'.v y := fun y hy => by
        rw [hF4'.v y hy, hσ3, upd_ne (by rintro rfl; exact hy (by simp [LabVar])), hσ2,
          upd_ne (by rintro rfl; exact hy (by simp [LabVar])), upd_ne (by rintro rfl; exact hy (by simp [LabVar]))]
      refine (runs_seta hL hR4 (arr_lt n aLAB (by decide)) (nv_lt n sDV (by decide)) (nv_lt n sDP (by decide))
        (by rw [asize_hi n aLAB (by decide) (by decide), v4, v3]; omega)).then ?_
      rintro m5 _ ⟨rfl, hR5⟩
      refine (runs_seta hL hR5 (arr_lt n aMA (by decide)) (nv_lt n sDV (by decide)) (nv_lt n vZ (by decide))
        (by simp only [AState.setA_v]; rw [asize_hi n aMA (by decide) (by decide), v4, v3]; omega)).then ?_
      rintro m6 _ ⟨rfl, hR6⟩
      refine (runs_seta hL hR6 (arr_lt n aMB (by decide)) (nv_lt n sDV (by decide)) (nv_lt n vZ (by decide))
        (by simp only [AState.setA_v]; rw [asize_hi n aMB (by decide) (by decide), v4, v3]; omega)).mono ?_
      rintro m7 k ⟨rfl, hR7⟩
      have z4 : σ4.v vZ = 0 := by rw [hF4.v vZ nZ]; exact hZ
      have hmem : ∀ x, x ∈ l.take (j + 1) ↔ x ∈ l.take j ∨ x = v := by
        intro x; rw [take_succ_eq hjl, List.mem_append, List.mem_singleton]
      refine ⟨_, hR7, by simp only [AState.setA_v]; rw [k4', hσ3, upd_ne (by decide), hσ2,
          upd_ne (by decide), upd_ne (by decide), hjv],
        by simp only [AState.setA_v]; rw [e34 _ nS, hsv], by omega,
        ((hF4.setA _ _ _ (Or.inl rfl)).setA _ _ _ (Or.inr (Or.inl rfl))).setA _ _ _ (Or.inr (Or.inr rfl)),
        fun x => ?_, fun x => ?_, fun x => ?_, ?_, ?_, ?_⟩
      · simp only [AState.setA_a, AState.setA_v, Function.update_apply, v4, v3, p4', a4]
        simp only [show (aLAB = aMB) = False by decide, show (aLAB = aMA) = False by decide, show (aMA = aLAB) = False by decide, show (aMA = aMB) = False by decide, show (aMB = aMA) = False by decide, show (aMB = aLAB) = False by decide, if_false, if_true]
        by_cases hx : x = v
        · rw [hx, Function.update_self, if_pos ((hmem _).2 (Or.inr rfl))]
        · rw [Function.update_of_ne hx, h3 x]
          by_cases hx' : x ∈ l.take j
          · rw [if_pos hx', if_pos ((hmem x).2 (Or.inl hx'))]
          · rw [if_neg hx', if_neg (fun h => ((hmem x).1 h).elim hx' hx)]
      · simp only [AState.setA_a, AState.setA_v, Function.update_apply, v4, v3, z4, a4]
        simp only [show (aLAB = aMB) = False by decide, show (aLAB = aMA) = False by decide, show (aMA = aLAB) = False by decide, show (aMA = aMB) = False by decide, show (aMB = aMA) = False by decide, show (aMB = aLAB) = False by decide, if_false, if_true]
        by_cases hx : x = v
        · rw [hx, Function.update_self, if_pos ((hmem _).2 (Or.inr rfl))]
        · rw [Function.update_of_ne hx, h4 x]
          by_cases hx' : x ∈ l.take j
          · rw [if_pos hx', if_pos ((hmem x).2 (Or.inl hx'))]
          · rw [if_neg hx', if_neg (fun h => ((hmem x).1 h).elim hx' hx)]
      · simp only [AState.setA_a, AState.setA_v, Function.update_apply, v4, v3, z4, a4]
        simp only [show (aLAB = aMB) = False by decide, show (aLAB = aMA) = False by decide, show (aMA = aLAB) = False by decide, show (aMA = aMB) = False by decide, show (aMB = aMA) = False by decide, show (aMB = aLAB) = False by decide, if_false, if_true]
        by_cases hx : x = v
        · rw [hx, Function.update_self, if_pos ((hmem _).2 (Or.inr rfl))]
        · rw [Function.update_of_ne hx, h5 x]
          by_cases hx' : x ∈ l.take j
          · rw [if_pos hx', if_pos ((hmem x).2 (Or.inl hx'))]
          · rw [if_neg hx', if_neg (fun h => ((hmem x).1 h).elim hx' hx)]
      · simp only [AState.setA_v]
        rw [na4, p4', take_succ_eq hjl, List.countP_append, ← hvdef, hσ3, upd_ne (by decide), hσ2,
          upd_ne (by decide), upd_ne (by decide), h6]
        by_cases hp : labOf MA MB v = 1 <;> simp [hp]
      · simp only [AState.setA_v]
        rw [nb4, p4', take_succ_eq hjl, List.countP_append, ← hvdef, hσ3, upd_ne (by decide), hσ2,
          upd_ne (by decide), upd_ne (by decide), h7]
        by_cases hp : labOf MA MB v = 2 <;> simp [hp]
      · simp only [AState.setA_v]
        rw [nx4, p4', take_succ_eq hjl, List.countP_append, ← hvdef, hσ3, upd_ne (by decide), hσ2,
          upd_ne (by decide), upd_ne (by decide), h8]
        by_cases hp : labOf MA MB v = 3 <;> simp [hp])
    (fun σ' m' acc hR' _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨by omega, σ', hR', h2, by
      rw [← hlen, List.take_length] at h3; exact h3, by rw [← hlen, List.take_length] at h4; exact h4,
      by rw [← hlen, List.take_length] at h5; exact h5, by rw [← hlen, List.take_length] at h6; exact h6,
      by rw [← hlen, List.take_length] at h7; exact h7, by rw [← hlen, List.take_length] at h8; exact h8⟩)
    σ3 m3 0 hR3 (by rw [hF3.v sS nS]) ⟨by omega, hF3, fun x => by simp [hσ3, LB], fun x => by simp [hσ3, MA],
      fun x => by simp [hσ3, MB], by rw [hσ3]; simp, by rw [hσ3]; simp, by rw [hσ3]; simp⟩
  refine this.mono ?_
  rintro m' k ⟨hk, h⟩
  exact ⟨by omega, h⟩

end Solver
end WSL
end

-- ===== from Solutions/WS/SpSplit2.lean =====
section
/-! # Split: checking a labelling and running the flow -/

set_option autoImplicit false
open scoped BigOperators

namespace WSL
namespace Solver
open WilliamsonShmoys Flow

def chkFlow (n : ℕ) : Stmt :=
  let L := layout n
  L.addv sDP sNA sNA ;; L.addv sDP sDP sNA ;; L.addv sDR sS sS ;;
  .ite (L.cLe sDP sDR) (L.addv sDP sNB sNB ;; L.addv sDP sDP sNB ;;
    .ite (L.cLe sDP sDR) (.ite (L.cLe sNX sW1)
      (L.subv sCF sW1 sNX ;; flowStmt n ;; .ite (L.cGt sFND vZ) (L.setv sGOT 1) .skip) .skip) .skip) .skip

def ChkVar (x : ℕ) : Prop := RoundVar x ∨ x = sDP ∨ x = sDR ∨ x = sCF ∨ x = sGOT

theorem chkVar_sp (x : ℕ) (h : ChkVar x) : SpVar x := by
  rcases h with h | h | h | h | h
  · exact roundVar_sp x h
  all_goals (subst h; unfold SpVar; decide)

theorem flowCost_mono {n : ℕ} {edge : Fin n → Fin n → Bool} {c c' : ℕ} (h : c ≤ c') :
    flowCost n edge c ≤ flowCost n edge c' := by
  unfold flowCost; have := Nat.mul_le_mul_right (roundCost n edge + 2) (show c + 2 ≤ c' + 2 by omega)
  omega

theorem runs_chkFlow {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} (σ : AState) (mm : Mem)
    (hR : Rel (layout n) σ mm) (hC : FCtx n edge i σ) (hG : σ.v sGOT = 0) :
    Runs (chkFlow n) mm (fun m' k => k ≤ 30 + flowCost n edge (σ.v sW1) ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame ChkVar FlowArr σ σ' ∧
      ((σ'.v sGOT = 1 ∧ 3 * σ.v sNA ≤ 2 * σ.v sS ∧ 3 * σ.v sNB ≤ 2 * σ.v sS ∧ σ.v sNX ≤ σ.v sW1 ∧
        Flow.Inv n (netOf n edge σ i) (FS σ') ∧ val n (FS σ') ≤ σ.v sW1 - σ.v sNX ∧
        ClosedW n (netOf n edge σ i) (FS σ') (σ'.a aVS)) ∨
       (σ'.v sGOT = 0 ∧ (¬ (3 * σ.v sNA ≤ 2 * σ.v sS ∧ 3 * σ.v sNB ≤ 2 * σ.v sS ∧ σ.v sNX ≤ σ.v sW1) ∨
        (Flow.Inv n (netOf n edge σ i) (FS σ') ∧ val n (FS σ') = σ.v sW1 - σ.v sNX + 1))))) := by
  have hL := layout_wf n
  unfold chkFlow
  refine (runs_addv hL hR (writable n sDP (by decide) (by decide)) (nv_lt n sNA (by decide))
    (nv_lt n sNA (by decide))).then ?_
  rintro m1 _ ⟨rfl, hR1⟩
  refine (runs_addv hL hR1 (writable n sDP (by decide) (by decide)) (nv_lt n sDP (by decide))
    (nv_lt n sNA (by decide))).then ?_
  rintro m2 _ ⟨rfl, hR2⟩
  refine (runs_addv hL hR2 (writable n sDR (by decide) (by decide)) (nv_lt n sS (by decide))
    (nv_lt n sS (by decide))).then ?_
  rintro m3 _ ⟨rfl, hR3⟩
  obtain ⟨σ3, hσ3, hR3⟩ := hR3.gen
  have hF3 : Frame ChkVar FlowArr σ σ3 := by
    rw [hσ3]; exact ((Frame.of_setV _ _ (by simp [ChkVar])).setV _ _ (by simp [ChkVar])).setV _ _
      (by simp [ChkVar])
  have e3 : ∀ y, y ≠ sDP → y ≠ sDR → σ3.v y = σ.v y := fun y h1 h2 => by
    rw [hσ3, upd_ne h2, upd_ne h1, upd_ne h1]
  have p3 : σ3.v sDP = 3 * σ.v sNA := by
    rw [hσ3, upd_ne (by decide), upd_eq, upd_eq, upd_ne (by decide)]; ring
  have r3 : σ3.v sDR = 2 * σ.v sS := by
    rw [hσ3, upd_eq, upd_ne (by decide), upd_ne (by decide)]; ring
  have a3 : σ3.a = σ.a := by rw [hσ3]; rfl
  have FS3 : FS σ3 = FS σ := by rw [hσ3]; rfl
  have g3 : σ3.v sGOT = 0 := by rw [e3 _ (by decide) (by decide)]; exact hG
  refine Runs.ite (fun hc1 => ?_) (fun hc1 => ?_)
  swap
  · rw [cLe_eval hL hR3 (nv_lt n sDP (by decide)) (nv_lt n sDR (by decide)), p3, r3] at hc1
    exact Runs.skip ⟨by omega, σ3, hR3, hF3, Or.inr ⟨g3, Or.inl (fun h => hc1 h.1)⟩⟩
  rw [cLe_eval hL hR3 (nv_lt n sDP (by decide)) (nv_lt n sDR (by decide)), p3, r3] at hc1
  refine (runs_addv hL hR3 (writable n sDP (by decide) (by decide)) (nv_lt n sNB (by decide))
    (nv_lt n sNB (by decide))).then ?_
  rintro m4 _ ⟨rfl, hR4⟩
  refine (runs_addv hL hR4 (writable n sDP (by decide) (by decide)) (nv_lt n sDP (by decide))
    (nv_lt n sNB (by decide))).then ?_
  rintro m5 _ ⟨rfl, hR5⟩
  obtain ⟨σ5, hσ5, hR5⟩ := hR5.gen
  have hF5 : Frame ChkVar FlowArr σ σ5 := by
    rw [hσ5]; exact (hF3.setV _ _ (by simp [ChkVar])).setV _ _ (by simp [ChkVar])
  have e5 : ∀ y, y ≠ sDP → y ≠ sDR → σ5.v y = σ.v y := fun y h1 h2 => by
    rw [hσ5, upd_ne h1, upd_ne h1, e3 y h1 h2]
  have p5 : σ5.v sDP = 3 * σ.v sNB := by
    rw [hσ5, upd_eq, upd_eq, upd_ne (by decide), e3 _ (by decide) (by decide)]; ring
  have r5 : σ5.v sDR = 2 * σ.v sS := by rw [hσ5, upd_ne (by decide), upd_ne (by decide), r3]
  have a5 : σ5.a = σ.a := by rw [hσ5, ← a3]; rfl
  have g5 : σ5.v sGOT = 0 := by rw [e5 _ (by decide) (by decide)]; exact hG
  refine Runs.ite (fun hc2 => ?_) (fun hc2 => ?_)
  swap
  · rw [cLe_eval hL hR5 (nv_lt n sDP (by decide)) (nv_lt n sDR (by decide)), p5, r5] at hc2
    exact Runs.skip ⟨by omega, σ5, hR5, hF5, Or.inr ⟨g5, Or.inl (fun h => hc2 h.2.1)⟩⟩
  rw [cLe_eval hL hR5 (nv_lt n sDP (by decide)) (nv_lt n sDR (by decide)), p5, r5] at hc2
  refine Runs.ite (fun hc3 => ?_) (fun hc3 => ?_)
  swap
  · rw [cLe_eval hL hR5 (nv_lt n sNX (by decide)) (nv_lt n sW1 (by decide)),
      e5 _ (by decide) (by decide), e5 _ (by decide) (by decide)] at hc3
    exact Runs.skip ⟨by omega, σ5, hR5, hF5, Or.inr ⟨g5, Or.inl (fun h => hc3 h.2.2)⟩⟩
  rw [cLe_eval hL hR5 (nv_lt n sNX (by decide)) (nv_lt n sW1 (by decide)),
    e5 _ (by decide) (by decide), e5 _ (by decide) (by decide)] at hc3
  refine (runs_subv hL hR5 (writable n sCF (by decide) (by decide)) (nv_lt n sW1 (by decide))
    (nv_lt n sNX (by decide))).then ?_
  rintro m6 _ ⟨rfl, hR6⟩
  obtain ⟨σ6, hσ6, hR6⟩ := hR6.gen
  have hF6 : Frame ChkVar FlowArr σ σ6 := by rw [hσ6]; exact hF5.setV _ _ (by simp [ChkVar])
  have c6 : σ6.v sCF = σ.v sW1 - σ.v sNX := by
    rw [hσ6, upd_eq, e5 _ (by decide) (by decide), e5 _ (by decide) (by decide)]
  have g6 : σ6.v sGOT = 0 := by rw [hσ6, upd_ne (by decide)]; exact g5
  have a6 : σ6.a = σ.a := by rw [hσ6, ← a5]; rfl
  have hC6 := hC.frame hF6 chkVar_sp (fun A h => h)
  have hnet6 : netOf n edge σ6 i = netOf n edge σ i := netOf_congr (by rw [a6]) (by rw [a6])
  refine (runs_flow σ6 m6 hR6 hC6).then ?_
  rintro m7 k7 ⟨hk7, σ7, hR7, hF7, hI7, hval7, hres7⟩
  rw [hnet6] at hI7 hres7
  rw [c6] at hk7 hres7
  have hF7' : Frame ChkVar FlowArr σ σ7 := hF6.trans (hF7.mono (fun y h => Or.inl h) (fun A h => h))
  have nG : ¬ RoundVar sGOT := by
    unfold RoundVar BFSVar InitVar StepVar InVar OutVar RestVar ScanVar SBVarS AugVar; decide
  have g7 : σ7.v sGOT = 0 := by rw [hF7.v sGOT nG]; exact g6
  have hC7 := hC.frame hF7' chkVar_sp (fun A h => h)
  have hcost : flowCost n edge (σ.v sW1 - σ.v sNX) ≤ flowCost n edge (σ.v sW1) := flowCost_mono (by omega)
  refine Runs.ite (fun hc4 => ?_) (fun hc4 => ?_)
  · rw [cGt_eval hL hR7 (nv_lt n sFND (by decide)) (nv_lt n vZ (by decide)), hC7.Z] at hc4
    rcases hres7 with ⟨hF1, hK, hcl⟩ | ⟨hF0, -⟩
    swap; · omega
    refine (runs_setv hL hR7 (writable n sGOT (by decide) (by decide)) 1).mono ?_
    rintro m8 k ⟨rfl, hR8⟩
    exact ⟨by omega, _, hR8, hF7'.setV _ _ (by simp [ChkVar]), Or.inl ⟨by rw [upd_eq], hc1, hc2, hc3,
      by rw [fs_setV]; exact hI7, by rw [fs_setV, hval7]; exact hK, by simpa using hcl⟩⟩
  · rw [cGt_eval hL hR7 (nv_lt n sFND (by decide)) (nv_lt n vZ (by decide)), hC7.Z] at hc4
    rcases hres7 with ⟨hF1, hK, hcl⟩ | ⟨hF0, hK⟩
    · omega
    exact Runs.skip ⟨by omega, σ7, hR7, hF7', Or.inr ⟨g7, Or.inr ⟨hI7, by rw [hval7, hK]⟩⟩⟩

theorem heapList_eqh {σ σ' : AState} (h : σ'.h = σ.h) (b l : ℕ) : heapList σ' b l = heapList σ b l := by
  unfold heapList; rw [h]

theorem FCtx.frame' {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ σ' : AState}
    (h : FCtx n edge i σ) {VP AP : ℕ → Prop} (hF : Frame VP AP σ σ') (hv : ∀ x, VP x → SpVar x)
    (ha : ∀ A, AP A → 22 ≤ A) : FCtx n edge i σ' := by
  have hv' : ∀ x, ¬ SpVar x → σ'.v x = σ.v x := fun x hx => hF.v x (fun h => hx (hv x h))
  have ha' : ∀ A, A < 22 → σ'.a A = σ.a A := fun A hA => hF.a A (fun h => by have := ha A h; omega)
  exact ⟨by rw [hv' vN (by unfold SpVar; decide)]; exact h.N, by rw [hv' vZ (by unfold SpVar; decide)]; exact h.Z,
    by rw [hv' vONE (by unfold SpVar; decide)]; exact h.ONE, by rw [hv' vNI (by unfold SpVar; decide)]; exact h.ni,
    h.rows.congr (ha' _ (by decide)) (ha' _ (by decide)) (ha' _ (by decide)) (ha' _ (by decide))⟩

/-- The labelling encoded by the pair of masks `(a, b)` (on the list `S`). -/
def labAB (S : List ℕ) (a b x : ℕ) : ℕ :=
  if bitsFrom S a 0 x then 1 else if bitsFrom S b 0 x then 2 else 3

def cnt (S : List ℕ) (a b k : ℕ) : ℕ := S.countP (fun x => labAB S a b x = k)

def ChecksL (S : List ℕ) (a b W1 : ℕ) : Prop :=
  3 * cnt S a b 1 ≤ 2 * S.length ∧ 3 * cnt S a b 2 ≤ 2 * S.length ∧ cnt S a b 3 ≤ W1

def tryStmt (n : ℕ) : Stmt := decStmt n aMA sRA ;; decStmt n aMB sRB ;; labScan n ;; chkFlow n

def TryVar (x : ℕ) : Prop := DecVar x ∨ LabVar x ∨ ChkVar x
def TryArr (A : ℕ) : Prop := LabArr A ∨ FlowArr A

theorem tryArr_ge (A : ℕ) (h : TryArr A) : 22 ≤ A := by
  rcases h with (h | h | h) | ((h | h | h) | (h | h | h)) <;> subst h <;> decide

theorem tryVar_sp (x : ℕ) (h : TryVar x) : SpVar x := by
  rcases h with h | h | h
  · rcases h with h | h | h | h <;> subst h <;> unfold SpVar <;> decide
  · rcases h with h | h | h | h | h | h | h <;> subst h <;> unfold SpVar <;> decide
  · exact chkVar_sp x h

def tryCost (n : ℕ) (edge : Fin n → Fin n → Bool) (s W1 : ℕ) : ℕ := 60 * s + 50 + flowCost n edge W1

theorem runs_try {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} (σ : AState) (mm : Mem)
    (hR : Rel (layout n) σ mm) (hC : FCtx n edge i σ) (hG : σ.v sGOT = 0)
    (hpw : ∀ k ≤ σ.v sS, σ.a aPW k = 2 ^ k) (hl : VList n (heapList σ (σ.v sSB) (σ.v sS)))
    (ha : σ.v sRA < 2 ^ σ.v sS) (hb : σ.v sRB < 2 ^ σ.v sS)
    (hMA : ∀ x ∈ heapList σ (σ.v sSB) (σ.v sS), σ.a aMA x = 0)
    (hMB : ∀ x ∈ heapList σ (σ.v sSB) (σ.v sS), σ.a aMB x = 0) :
    Runs (tryStmt n) mm (fun m' k => k ≤ tryCost n edge (σ.v sS) (σ.v sW1) ∧ ∃ σ', Rel (layout n) σ' m' ∧
      Frame TryVar TryArr σ σ' ∧
      (∀ x, σ'.a aLAB x = if x ∈ heapList σ (σ.v sSB) (σ.v sS) then
        labAB (heapList σ (σ.v sSB) (σ.v sS)) (σ.v sRA) (σ.v sRB) x else σ.a aLAB x) ∧
      (∀ x, σ'.a aMA x = if x ∈ heapList σ (σ.v sSB) (σ.v sS) then 0 else σ.a aMA x) ∧
      (∀ x, σ'.a aMB x = if x ∈ heapList σ (σ.v sSB) (σ.v sS) then 0 else σ.a aMB x) ∧
      ((σ'.v sGOT = 1 ∧ ChecksL (heapList σ (σ.v sSB) (σ.v sS)) (σ.v sRA) (σ.v sRB) (σ.v sW1) ∧
        Flow.Inv n (netOf n edge σ' i) (FS σ') ∧
        val n (FS σ') ≤ σ.v sW1 - cnt (heapList σ (σ.v sSB) (σ.v sS)) (σ.v sRA) (σ.v sRB) 3 ∧
        ClosedW n (netOf n edge σ' i) (FS σ') (σ'.a aVS)) ∨
       (σ'.v sGOT = 0 ∧ (¬ ChecksL (heapList σ (σ.v sSB) (σ.v sS)) (σ.v sRA) (σ.v sRB) (σ.v sW1) ∨
        (Flow.Inv n (netOf n edge σ' i) (FS σ') ∧
          val n (FS σ') = σ.v sW1 - cnt (heapList σ (σ.v sSB) (σ.v sS)) (σ.v sRA) (σ.v sRB) 3 + 1))))) := by
  have hL := layout_wf n
  set S := heapList σ (σ.v sSB) (σ.v sS)
  have hlen : S.length = σ.v sS := heapList_length _ _ _
  unfold tryStmt
  refine (runs_dec aMA sRA (by decide) (by decide) (by decide) (by decide) (by unfold DecVar; decide)
    σ mm hR hC.Z hC.ONE hpw hl ha).then ?_
  rintro m1 k1 ⟨hk1, σ1, hR1, hF1, hA1⟩
  change ∀ x, σ1.a aMA x = if bitsFrom S (σ.v sRA) 0 x then 1 else σ.a aMA x at hA1
  have nD : ∀ y, y = sS ∨ y = sSB ∨ y = sRB ∨ y = sW1 ∨ y = sGOT → ¬ DecVar y := by
    intro y hy; rcases hy with h | h | h | h | h <;> subst h <;> unfold DecVar <;> decide
  have s1 : σ1.v sS = σ.v sS := hF1.v _ (nD _ (Or.inl rfl))
  have sb1 : σ1.v sSB = σ.v sSB := hF1.v _ (nD _ (Or.inr (Or.inl rfl)))
  have S1 : heapList σ1 (σ1.v sSB) (σ1.v sS) = S := by rw [s1, sb1, heapList_eqh hF1.h]
  have hC1 := hC.frame' hF1 (fun y h => by rcases h with h | h | h | h <;> subst h <;> unfold SpVar <;> decide)
    (fun A h => by subst h; decide)
  refine (runs_dec aMB sRB (by decide) (by decide) (by decide) (by decide) (by unfold DecVar; decide)
    σ1 m1 hR1 hC1.Z hC1.ONE (by rw [s1, hF1.a aPW (by decide)]; exact hpw) (by rw [S1]; exact hl)
    (by rw [s1, hF1.v _ (nD _ (Or.inr (Or.inr (Or.inl rfl))))]; exact hb)).then ?_
  rintro m2 k2 ⟨hk2, σ2, hR2, hF2, hB2⟩
  rw [S1] at hB2
  rw [s1] at hk2
  have s2 : σ2.v sS = σ.v sS := by rw [hF2.v _ (nD _ (Or.inl rfl)), s1]
  have sb2 : σ2.v sSB = σ.v sSB := by rw [hF2.v _ (nD _ (Or.inr (Or.inl rfl))), sb1]
  have S2 : heapList σ2 (σ2.v sSB) (σ2.v sS) = S := by
    rw [s2, sb2, heapList_eqh (show σ2.h = σ.h by rw [hF2.h, hF1.h])]
  have hC2 := hC1.frame' hF2 (fun y h => by rcases h with h | h | h | h <;> subst h <;> unfold SpVar <;> decide)
    (fun A h => by subst h; decide)
  have rb1 : σ1.v sRB = σ.v sRB := hF1.v _ (nD _ (Or.inr (Or.inr (Or.inl rfl))))
  rw [rb1] at hB2
  refine (runs_labScan σ2 m2 hR2 hC2.Z (by rw [S2]; exact hl)).then ?_
  rintro m3 k3 ⟨hk3, σ3, hR3, hF3, hL3, hMA3, hMB3, na3, nb3, nx3⟩
  rw [S2] at hL3 hMA3 hMB3 na3 nb3 nx3
  rw [s2] at hk3
  -- the decoded masks give `labAB`
  have hMA2 : ∀ x, σ2.a aMA x = σ1.a aMA x := fun x => by rw [hF2.a aMA (by decide)]
  have hlab : ∀ x ∈ S, labOf (σ2.a aMA) (σ2.a aMB) x = labAB S (σ.v sRA) (σ.v sRB) x := by
    intro x hx
    unfold labOf labAB
    rw [hMA2, hA1, hB2, hF1.a aMB (by decide)]
    by_cases h1 : bitsFrom S (σ.v sRA) 0 x
    · simp [h1]
    · by_cases h2 : bitsFrom S (σ.v sRB) 0 x
      · simp [h1, h2, hMA x hx]
      · simp [h1, h2, hMA x hx, hMB x hx]
  have hcnt : ∀ k, S.countP (fun x => labOf (σ2.a aMA) (σ2.a aMB) x = k) = cnt S (σ.v sRA) (σ.v sRB) k := by
    intro k; unfold cnt; apply List.countP_congr; intro x hx; simp only [decide_eq_true_eq, hlab x hx]
  rw [hcnt] at na3 nb3 nx3
  have nL : ∀ y, y = sS ∨ y = sW1 ∨ y = sGOT → ¬ LabVar y := by
    intro y hy; rcases hy with h | h | h <;> subst h <;> unfold LabVar <;> decide
  have s3 : σ3.v sS = σ.v sS := by rw [hF3.v _ (nL _ (Or.inl rfl)), s2]
  have w3 : σ3.v sW1 = σ.v sW1 := by
    rw [hF3.v _ (nL _ (Or.inr (Or.inl rfl))), hF2.v _ (nD _ (by simp)), hF1.v _ (nD _ (by simp))]
  have g3 : σ3.v sGOT = 0 := by
    rw [hF3.v _ (nL _ (Or.inr (Or.inr rfl))), hF2.v _ (nD _ (by simp)), hF1.v _ (nD _ (by simp)), hG]
  have hC3 := hC2.frame' hF3 (fun y h => by
      rcases h with h | h | h | h | h | h | h <;> subst h <;> unfold SpVar <;> decide)
    (fun A h => by rcases h with h | h | h <;> subst h <;> decide)
  refine (runs_chkFlow σ3 m3 hR3 hC3 g3).mono ?_
  rintro m4 k4 ⟨hk4, σ4, hR4, hF4, hres⟩
  rw [s3, w3, na3, nb3, nx3] at hres
  rw [w3] at hk4
  have nF : ∀ A, A = aLAB ∨ A = aMA ∨ A = aMB ∨ A = aOWN → ¬ FlowArr A := by
    intro A hA; rcases hA with h | h | h | h <;> subst h <;> unfold FlowArr BArr AugArr <;> decide
  have hnet : netOf n edge σ4 i = netOf n edge σ3 i := by
    unfold netOf; rw [hF4.a aOWN (nF _ (by simp)), hF4.a aLAB (nF _ (by simp))]
  rw [← hnet] at hres
  have hlen' : S.length = σ.v sS := hlen
  have memS : ∀ t x, bitsFrom S t 0 x → x ∈ S := by
    rintro t x ⟨k, hk, -, hx, -⟩
    rw [← hx, List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  refine ⟨by unfold tryCost; omega, σ4, hR4, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hF1.mono (fun x h => Or.inl h) (fun A h => by subst h; exact Or.inl (Or.inr (Or.inl rfl)))).trans
      (hF2.mono (fun x h => Or.inl h) (fun A h => by subst h; exact Or.inl (Or.inr (Or.inr rfl))))).trans
      ((hF3.mono (fun x h => Or.inr (Or.inl h)) (fun A h => Or.inl h)).trans
        (hF4.mono (fun x h => Or.inr (Or.inr h)) (fun A h => Or.inr h)))
  · intro x
    rw [hF4.a aLAB (nF _ (by simp)), hL3 x, hF2.a aLAB (by decide), hF1.a aLAB (by decide)]
    split_ifs with hx
    · exact hlab x hx
    · rfl
  · intro x
    rw [hF4.a aMA (nF _ (by simp)), hMA3 x, hMA2, hA1]
    split_ifs with hx h1 <;> first | rfl | exact absurd (memS _ _ h1) hx
  · intro x
    rw [hF4.a aMB (nF _ (by simp)), hMB3 x, hB2, hF1.a aMB (by decide)]
    split_ifs with hx h1 <;> first | rfl | exact absurd (memS _ _ h1) hx
  · rcases hres with ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, ⟨by rw [hlen']; exact h2, by rw [hlen']; exact h3, h4⟩, h5, h6, h7⟩
    · refine Or.inr ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl (fun ⟨a1, a2, a3⟩ => h2 ⟨by rw [← hlen']; exact a1, by rw [← hlen']; exact a2, a3⟩)
      · exact Or.inr h2

end Solver
end WSL
end

-- ===== from Solutions/WS/SpSplit3.lean =====
section
/-! # The separator split: the double loop over partitions `(a, b)` -/

set_option autoImplicit false

namespace WSL
namespace Solver
open WilliamsonShmoys Flow

/-- Labels after trying the masks `(a, b)`: `labAB` on `S`, the old labels `L0` elsewhere. -/
def labF (L0 : ℕ → ℕ) (S : List ℕ) (a b x : ℕ) : ℕ := if x ∈ S then labAB S a b x else L0 x

/-- The network of the attempt `(a, b)`. -/
def netA (n : ℕ) (edge : Fin n → Fin n → Bool) (own L0 : ℕ → ℕ) (S : List ℕ) (a b i : ℕ) :
    Flow.Net where
  inH v := v < n ∧ (own v = i ∨ labF L0 S a b v = 1 ∨ labF L0 S a b v = 2)
  adj u v := adjN n edge u v
  pa v := labF L0 S a b v = 1
  pb v := labF L0 S a b v = 2

theorem netOf_eqA {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ : AState} {L0 : ℕ → ℕ}
    {S : List ℕ} {a b : ℕ} (h : ∀ x, σ.a aLAB x = labF L0 S a b x) :
    netOf n edge σ i = netA n edge (σ.a aOWN) L0 S a b i := by
  have : σ.a aLAB = labF L0 S a b := funext h
  unfold netOf netA; rw [this]

/-- The attempt `(a, b)` is rejected. -/
def Fails (n : ℕ) (edge : Fin n → Fin n → Bool) (own L0 : ℕ → ℕ) (S : List ℕ) (W1 i a b : ℕ) :
    Prop :=
  ¬ ChecksL S a b W1 ∨
    ∃ F, Flow.Inv n (netA n edge own L0 S a b i) F ∧ val n F = W1 - cnt S a b 3 + 1

/-- An accepted attempt, recorded in the state. -/
def Good (n : ℕ) (edge : Fin n → Fin n → Bool) (i : ℕ) (S : List ℕ) (W1 : ℕ) (σ : AState) : Prop :=
  ∃ a b, ChecksL S a b W1 ∧ (∀ x ∈ S, σ.a aLAB x = labAB S a b x) ∧
    Flow.Inv n (netOf n edge σ i) (FS σ) ∧ val n (FS σ) ≤ W1 - cnt S a b 3 ∧
    ClosedW n (netOf n edge σ i) (FS σ) (σ.a aVS)

/-- All attempts before `(a, b)` in lexicographic order are rejected. -/
def DoneAB (P : ℕ) (fails : ℕ → ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ a' b', b' < P → (a' < a ∨ (a' = a ∧ b' < b)) → fails a' b'

theorem doneAB_next {P : ℕ} {fails : ℕ → ℕ → Prop} {a : ℕ} (h : DoneAB P fails a P) :
    DoneAB P fails (a + 1) 0 := by
  intro a' b' hb h'
  rcases h' with h' | ⟨_, h'⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h' | h'
    · exact h a' b' hb (Or.inl h')
    · exact h a' b' hb (Or.inr ⟨h', hb⟩)
  · omega

def SVar (x : ℕ) : Prop := TryVar x ∨ x = sRA ∨ x = sRB

theorem nsvar_pw : ¬ SVar sPW := by
  unfold SVar TryVar DecVar LabVar ChkVar RoundVar BFSVar AugVar InitVar StepVar InVar OutVar
    RestVar ScanVar SBVarS; decide

theorem sVar_sp (x : ℕ) (h : SVar x) : SpVar x := by
  rcases h with h | h | h
  · exact tryVar_sp x h
  all_goals (subst h; unfold SpVar; decide)

/-- What the partition loops preserve, relative to the state `σ0` at the start. -/
structure PCtx (σ0 σ : AState) : Prop where
  fr : Frame SVar TryArr σ0 σ
  ma : ∀ x ∈ heapList σ0 (σ0.v sSB) (σ0.v sS), σ.a aMA x = 0
  mb : ∀ x ∈ heapList σ0 (σ0.v sSB) (σ0.v sS), σ.a aMB x = 0
  lab : ∀ x, x ∉ heapList σ0 (σ0.v sSB) (σ0.v sS) → σ.a aLAB x = σ0.a aLAB x

theorem PCtx.setV {σ0 σ : AState} (h : PCtx σ0 σ) (x c : ℕ) (hx : SVar x) : PCtx σ0 (σ.setV x c) :=
  ⟨h.fr.setV x c hx, h.ma, h.mb, h.lab⟩

def PSt (n : ℕ) (edge : Fin n → Fin n → Bool) (i : ℕ) (σ0 σ : AState) (a b : ℕ) : Prop :=
  (σ.v sGOT = 1 ∧ Good n edge i (heapList σ0 (σ0.v sSB) (σ0.v sS)) (σ0.v sW1) σ) ∨
  (σ.v sGOT = 0 ∧ DoneAB (2 ^ σ0.v sS)
    (Fails n edge (σ0.a aOWN) (σ0.a aLAB) (heapList σ0 (σ0.v sSB) (σ0.v sS)) (σ0.v sW1) i) a b)

theorem PSt.setV {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} {σ0 σ : AState} {a b : ℕ}
    (h : PSt n edge i σ0 σ a b) (x c : ℕ) (hx : x ≠ sGOT) : PSt n edge i σ0 (σ.setV x c) a b := by
  have e1 : netOf n edge (σ.setV x c) i = netOf n edge σ i := rfl
  have e2 : FS (σ.setV x c) = FS σ := rfl
  have e3 : (σ.setV x c).v sGOT = σ.v sGOT := by
    simp only [AState.setV]; exact Function.update_of_ne (Ne.symm hx) _ _
  unfold PSt Good at *; rw [e1, e2, e3]; exact h

/-- Static facts about the start state of the loops. -/
structure PStart (n : ℕ) (edge : Fin n → Fin n → Bool) (i : ℕ) (σ0 : AState) : Prop where
  fc : FCtx n edge i σ0
  pw : ∀ k ≤ σ0.v sS, σ0.a aPW k = 2 ^ k
  vl : VList n (heapList σ0 (σ0.v sSB) (σ0.v sS))
  pws : σ0.v sPW = 2 ^ σ0.v sS

def innerBody (n : ℕ) : Stmt := .ite ((layout n).cGt sGOT vZ) .skip (tryStmt n)

theorem runs_innerBody {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} (σ0 σ : AState) (m : Mem)
    (a b : ℕ) (hS0 : PStart n edge i σ0) (hR : Rel (layout n) σ m) (hP : PCtx σ0 σ)
    (hSt : PSt n edge i σ0 σ a b) (ha : σ.v sRA = a) (hb : σ.v sRB = b)
    (haP : a < 2 ^ σ0.v sS) (hbP : b < 2 ^ σ0.v sS) :
    Runs (innerBody n) m (fun m' k => k ≤ tryCost n edge (σ0.v sS) (σ0.v sW1) + 2 ∧
      ∃ σ', Rel (layout n) σ' m' ∧ PCtx σ0 σ' ∧ PSt n edge i σ0 σ' a (b + 1) ∧
        σ'.v sRA = a ∧ σ'.v sRB = b) := by
  have hL := layout_wf n
  have hC : FCtx n edge i σ := hS0.fc.frame' hP.fr sVar_sp tryArr_ge
  have nS : ∀ y, y = sS ∨ y = sSB ∨ y = sW1 ∨ y = sPW → ¬ SVar y := by
    intro y hy; rcases hy with h | h | h | h <;> subst h <;>
      unfold SVar TryVar DecVar LabVar ChkVar RoundVar BFSVar AugVar InitVar StepVar InVar OutVar
        RestVar ScanVar SBVarS <;> decide
  have s1 : σ.v sS = σ0.v sS := hP.fr.v _ (nS _ (by simp))
  have sb1 : σ.v sSB = σ0.v sSB := hP.fr.v _ (nS _ (by simp))
  have w1 : σ.v sW1 = σ0.v sW1 := hP.fr.v _ (nS _ (by simp))
  have hS : heapList σ (σ.v sSB) (σ.v sS) = heapList σ0 (σ0.v sSB) (σ0.v sS) := by
    rw [s1, sb1, heapList_eqh hP.fr.h]
  unfold innerBody
  refine Runs.ite (fun hc => ?_) (fun hc => ?_)
  · rw [cGt_eval hL hR (nv_lt n sGOT (by decide)) (nv_lt n vZ (by decide)), hC.Z] at hc
    refine Runs.skip ⟨by omega, σ, hR, hP, ?_, ha, hb⟩
    rcases hSt with h | h
    · exact Or.inl h
    · omega
  · rw [cGt_eval hL hR (nv_lt n sGOT (by decide)) (nv_lt n vZ (by decide)), hC.Z] at hc
    have hG : σ.v sGOT = 0 := by omega
    have hDone : DoneAB (2 ^ σ0.v sS)
        (Fails n edge (σ0.a aOWN) (σ0.a aLAB) (heapList σ0 (σ0.v sSB) (σ0.v sS)) (σ0.v sW1) i) a b := by
      rcases hSt with h | h
      · omega
      · exact h.2
    refine (runs_try σ m hR hC hG (by rw [s1, hP.fr.a aPW (by
        unfold TryArr LabArr FlowArr BArr AugArr; decide)]; exact hS0.pw)
      (by rw [hS]; exact hS0.vl) (by rw [ha, s1]; exact haP) (by rw [hb, s1]; exact hbP)
      (by rw [hS]; exact hP.ma) (by rw [hS]; exact hP.mb)).mono ?_
    rintro m' k ⟨hk, σ', hR', hF', hLAB, hMA, hMB, hres⟩
    rw [hS] at hLAB hMA hMB hres
    simp only [s1, w1, ha, hb] at hk hres hLAB
    have nR : ∀ y, y = sRA ∨ y = sRB → ¬ TryVar y := by
      intro y hy; rcases hy with h | h <;> subst h <;>
        unfold TryVar DecVar LabVar ChkVar RoundVar BFSVar AugVar InitVar StepVar InVar OutVar
          RestVar ScanVar SBVarS <;> decide
    have ra' : σ'.v sRA = a := by rw [hF'.v _ (nR _ (Or.inl rfl)), ha]
    have rb' : σ'.v sRB = b := by rw [hF'.v _ (nR _ (Or.inr rfl)), hb]
    have hP' : PCtx σ0 σ' := by
      refine ⟨hP.fr.trans (hF'.mono (fun x h => Or.inl h) (fun A h => h)), fun x hx => ?_,
        fun x hx => ?_, fun x hx => ?_⟩
      · rw [hMA x, if_pos hx]
      · rw [hMB x, if_pos hx]
      · rw [hLAB x, if_neg hx]; exact hP.lab x hx
    refine ⟨by omega, σ', hR', hP', ?_, ra', rb'⟩
    rcases hres with ⟨g1, hck, hI, hv, hcl⟩ | ⟨g0, hf⟩
    · exact Or.inl ⟨g1, a, b, hck, fun x hx => by rw [hLAB x, if_pos hx], hI, hv, hcl⟩
    · refine Or.inr ⟨g0, fun a' b' hb' h' => ?_⟩
      rcases h' with h' | ⟨rfl, h'⟩
      · exact hDone a' b' hb' (Or.inl h')
      rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h' | rfl
      · exact hDone a' b' hb' (Or.inr ⟨rfl, h'⟩)
      rcases hf with hf | hf
      · exact Or.inl hf
      · refine Or.inr ⟨FS σ', ?_, hf.2⟩
        have hown : σ'.a aOWN = σ0.a aOWN := by
          rw [hF'.a aOWN (by unfold TryArr LabArr FlowArr BArr AugArr; decide),
            hP.fr.a aOWN (by unfold TryArr LabArr FlowArr BArr AugArr; decide)]
        have := hf.1
        rwa [netOf_eqA (L0 := σ0.a aLAB) (S := heapList σ0 (σ0.v sSB) (σ0.v sS)) (a := a') (b := b')
          (fun x => by
            rw [hLAB x]; unfold labF; split_ifs with hx
            · rfl
            · exact hP.lab x hx), hown] at this

def innerLoop (n : ℕ) : Stmt := (layout n).forUpA sRB sPW (innerBody n)

theorem runs_innerLoop {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} (σ0 σ : AState) (m : Mem)
    (a : ℕ) (hS0 : PStart n edge i σ0) (hR : Rel (layout n) σ m) (hP : PCtx σ0 σ)
    (hSt : PSt n edge i σ0 σ a 0) (ha : σ.v sRA = a) (haP : a < 2 ^ σ0.v sS) :
    Runs (innerLoop n) m (fun m' k =>
      k ≤ 2 + 2 ^ σ0.v sS * (tryCost n edge (σ0.v sS) (σ0.v sW1) + 5) ∧
      ∃ σ', Rel (layout n) σ' m' ∧ PCtx σ0 σ' ∧ PSt n edge i σ0 σ' (a + 1) 0 ∧ σ'.v sRA = a) := by
  have hL := layout_wf n
  set P := 2 ^ σ0.v sS
  set T := tryCost n edge (σ0.v sS) (σ0.v sW1)
  have hpw : σ.v sPW = P := by
    rw [hP.fr.v sPW nsvar_pw, hS0.pws]
  unfold innerLoop
  refine (runs_forUpA hL sRB sPW _ (fun j σ' acc => PCtx σ0 σ' ∧ PSt n edge i σ0 σ' a j ∧
      σ'.v sRA = a ∧ acc ≤ 1 + j * (T + 5))
    (fun m' k => k ≤ 2 + P * (T + 5) ∧ ∃ σ', Rel (layout n) σ' m' ∧ PCtx σ0 σ' ∧
      PSt n edge i σ0 σ' (a + 1) 0 ∧ σ'.v sRA = a) P
    (writable n sRB (by decide) (by decide)) (nv_lt n sPW (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h3, h4⟩ => ⟨h1.setV _ _ (Or.inr (Or.inr rfl)), h2.setV _ _ (by decide),
      by simp only [AState.setV]; rw [Function.update_of_ne (by decide)]; exact h3, h4⟩)
    ?_ ?_ σ m 0 hR hpw ⟨hP, hSt, ha, by omega⟩).mono (fun m' k h => by simpa using h)
  · rintro j σ' m' acc hj hR' hj' hN' ⟨h1, h2, h3, h4⟩
    refine (runs_innerBody σ0 σ' m' a j hS0 hR' h1 h2 h3 hj' haP hj).mono ?_
    rintro m'' k ⟨hk, σ'', hR'', h1', h2', h3', h4'⟩
    have hN'' : σ''.v sPW = P := by
      rw [h1'.fr.v sPW nsvar_pw, hS0.pws]
    refine ⟨σ'', hR'', h4', hN'', h1', h2', h3', ?_⟩
    have : (j + 1) * (T + 5) = j * (T + 5) + (T + 5) := by ring
    omega
  · rintro σ' m' acc hR' _ _ ⟨h1, h2, h3, h4⟩
    refine ⟨by
      have : P * (T + 5) = P * (T + 5) := rfl
      omega, σ', hR', h1, ?_, h3⟩
    rcases h2 with h2 | ⟨g, h2⟩
    · exact Or.inl h2
    · exact Or.inr ⟨g, doneAB_next h2⟩

def partLoop (n : ℕ) : Stmt := (layout n).forUpA sRA sPW (innerLoop n)

def partCost (n : ℕ) (edge : Fin n → Fin n → Bool) (s W1 : ℕ) : ℕ :=
  2 + 2 ^ s * (2 ^ s * (tryCost n edge s W1 + 5) + 5)

theorem runs_partLoop {n : ℕ} {edge : Fin n → Fin n → Bool} {i : ℕ} (σ0 : AState) (m : Mem)
    (hS0 : PStart n edge i σ0) (hR : Rel (layout n) σ0 m) (hG : σ0.v sGOT = 0)
    (hMA : ∀ x ∈ heapList σ0 (σ0.v sSB) (σ0.v sS), σ0.a aMA x = 0)
    (hMB : ∀ x ∈ heapList σ0 (σ0.v sSB) (σ0.v sS), σ0.a aMB x = 0) :
    Runs (partLoop n) m (fun m' k => k ≤ partCost n edge (σ0.v sS) (σ0.v sW1) ∧
      ∃ σ', Rel (layout n) σ' m' ∧ PCtx σ0 σ' ∧ PSt n edge i σ0 σ' (2 ^ σ0.v sS) 0) := by
  have hL := layout_wf n
  set P := 2 ^ σ0.v sS
  set T := tryCost n edge (σ0.v sS) (σ0.v sW1)
  have hP0 : PCtx σ0 σ0 := ⟨Frame.refl σ0, hMA, hMB, fun _ _ => rfl⟩
  have hSt0 : PSt n edge i σ0 σ0 0 0 := Or.inr ⟨hG, fun a' b' _ h => by omega⟩
  unfold partLoop
  refine (runs_forUpA hL sRA sPW _ (fun j σ' acc => PCtx σ0 σ' ∧ PSt n edge i σ0 σ' j 0 ∧
      acc ≤ 1 + j * (P * (T + 5) + 5))
    (fun m' k => k ≤ partCost n edge (σ0.v sS) (σ0.v sW1) ∧ ∃ σ', Rel (layout n) σ' m' ∧
      PCtx σ0 σ' ∧ PSt n edge i σ0 σ' P 0) P
    (writable n sRA (by decide) (by decide)) (nv_lt n sPW (by decide)) (by decide)
    (fun j σ' acc c ⟨h1, h2, h4⟩ => ⟨h1.setV _ _ (Or.inr (Or.inl rfl)), h2.setV _ _ (by decide), h4⟩)
    ?_ ?_ σ0 m 0 hR hS0.pws ⟨hP0, hSt0, by omega⟩).mono (fun m' k h => by simpa using h)
  · rintro j σ' m' acc hj hR' hj' hN' ⟨h1, h2, h4⟩
    refine (runs_innerLoop σ0 σ' m' j hS0 hR' h1 h2 hj' hj).mono ?_
    rintro m'' k ⟨hk, σ'', hR'', h1', h2', h3'⟩
    have hN'' : σ''.v sPW = P := by
      rw [h1'.fr.v sPW nsvar_pw, hS0.pws]
    refine ⟨σ'', hR'', h3', hN'', h1', h2', ?_⟩
    have : (j + 1) * (P * (T + 5) + 5) = j * (P * (T + 5) + 5) + (P * (T + 5) + 5) := by ring
    change k ≤ 2 + P * (T + 5) at hk
    omega
  · rintro σ' m' acc hR' _ _ ⟨h1, h2, h4⟩
    exact ⟨by unfold partCost; change acc + 1 ≤ 2 + P * (P * (T + 5) + 5); omega, σ', hR', h1, h2⟩

end Solver
end WSL
end


