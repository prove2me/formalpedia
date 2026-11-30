-- Prove2me | Definitions.hex_13.hex_4c.Def_PlanarHC_part3
-- name    : PlanarHC_part3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T09:15:22.708673+00:00
-- url     : https://prove2.me/theorems/134c94a3-2e62-59bf-91ea-7900cf7599cd
-- title:
--   Planar Hamiltonian cycle reduction, part 3 of 6
-- statement:
--   Part 3 of 6 of a self-contained, sorry-free formalization of the NP-hardness of Hamiltonian Cycle on planar graphs (Garey–Johnson–Tarjan 1976, Plesník 1979). This part contains the explicit grid layout: every vertex of the final instance becomes a lattice path (wire), every arc a unit grid edge between wire ends.
--
--   The parts are compiled separately only to respect the per-file compilation time limit; part 6 proves the statement of `TermCycDich.planar_hamiltonian_np_hard`.
--
--   **Formalization Note** The declaration `PlanarHC_part3` is a marker; the content lives in the namespaces `PlanarHC`, `PlanarHC.PCNF`, `PlanarHC.Comp`, `PlanarHC.Parse`, `PlanarHC.Conv` and `PlanarHC.Final`.
-- source:
--   M. R. Garey, D. S. Johnson, R. E. Tarjan, The planar Hamiltonian circuit problem is NP-complete, SIAM J. Comput. 5(4) (1976) 704-714; J. Plesník, The NP-completeness of the Hamiltonian cycle problem in planar digraphs with degree bound two, Inform. Process. Lett. 8 (1979) 199-201; cited in Bentert-Cavallaro-Wiederrecht, A Dichotomy for Terminal Cyclability, arXiv:2611.06234, p.67.

import Mathlib
import Definitions.hex_fc.hex_f3.Def_PlanarHC_part2

-- ===== Runs =====

set_option linter.unusedSectionVars false
namespace PlanarHC

/-- grid adjacency of lattice points -/
def gadj (p q : ℕ × ℕ) : Prop :=
  (p.1 + 1 = q.1 ∧ p.2 = q.2) ∨ (q.1 + 1 = p.1 ∧ p.2 = q.2) ∨
  (p.1 = q.1 ∧ p.2 + 1 = q.2) ∨ (p.1 = q.1 ∧ q.2 + 1 = p.2)

theorem gadj_symm {p q : ℕ × ℕ} (h : gadj p q) : gadj q p := by
  unfold gadj at *; omega

namespace Runs
def hF (x0 y n : ℕ) : List (ℕ × ℕ) := (List.range n).map (fun j => (x0 + j, y))
def hB (x0 y n : ℕ) : List (ℕ × ℕ) := (List.range n).map (fun j => (x0 - j, y))
def vF (x y0 n : ℕ) : List (ℕ × ℕ) := (List.range n).map (fun j => (x, y0 + j))
def vB (x y0 n : ℕ) : List (ℕ × ℕ) := (List.range n).map (fun j => (x, y0 - j))
end Runs

open Runs

theorem chain_map_range (f : ℕ → ℕ × ℕ) (n : ℕ) (h : ∀ j, j + 1 < n → gadj (f j) (f (j + 1))) :
    List.IsChain gadj ((List.range n).map f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append]
    rcases n with _ | n
    · simp
    · rw [List.isChain_append]
      refine ⟨ih (fun j hj => h j (by omega)), by simp, ?_⟩
      intro x hx y hy
      simp only [List.map_cons, List.map_nil, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [List.getLast?_map, List.getLast?_range] at hx
      simp at hx
      subst hx; subst hy
      exact h n (by omega)

theorem chain_hF (x0 y n : ℕ) : List.IsChain gadj (hF x0 y n) :=
  chain_map_range _ n (fun j _ => by unfold gadj; simp; omega)
theorem chain_vF (x y0 n : ℕ) : List.IsChain gadj (vF x y0 n) :=
  chain_map_range _ n (fun j _ => by unfold gadj; simp; omega)
theorem chain_hB (x0 y n : ℕ) (h : n ≤ x0 + 1) : List.IsChain gadj (hB x0 y n) :=
  chain_map_range _ n (fun j hj => by unfold gadj; simp; omega)
theorem chain_vB (x y0 n : ℕ) (h : n ≤ y0 + 1) : List.IsChain gadj (vB x y0 n) :=
  chain_map_range _ n (fun j hj => by unfold gadj; simp; omega)

theorem mem_hF (x0 y n : ℕ) (p : ℕ × ℕ) : p ∈ hF x0 y n ↔ p.2 = y ∧ x0 ≤ p.1 ∧ p.1 < x0 + n := by
  unfold hF; simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; simp; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨p.1 - x0, by omega, by ext <;> simp <;> omega⟩
theorem mem_vF (x y0 n : ℕ) (p : ℕ × ℕ) : p ∈ vF x y0 n ↔ p.1 = x ∧ y0 ≤ p.2 ∧ p.2 < y0 + n := by
  unfold vF; simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; simp; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨p.2 - y0, by omega, by ext <;> simp <;> omega⟩
theorem mem_hB (x0 y n : ℕ) (hn : n ≤ x0 + 1) (p : ℕ × ℕ) :
    p ∈ hB x0 y n ↔ p.2 = y ∧ p.1 ≤ x0 ∧ x0 < p.1 + n := by
  unfold hB; simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; simp; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨x0 - p.1, by omega, by ext <;> simp <;> omega⟩
theorem mem_vB (x y0 n : ℕ) (hn : n ≤ y0 + 1) (p : ℕ × ℕ) :
    p ∈ vB x y0 n ↔ p.1 = x ∧ p.2 ≤ y0 ∧ y0 < p.2 + n := by
  unfold vB; simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; simp; omega
  · rintro ⟨h1, h2, h3⟩; exact ⟨y0 - p.2, by omega, by ext <;> simp <;> omega⟩

theorem nodup_map_range (f : ℕ → ℕ × ℕ) (n : ℕ) (h : ∀ i j, i < n → j < n → f i = f j → i = j) :
    ((List.range n).map f).Nodup :=
  List.Nodup.map_on (fun i hi j hj e => h i j (List.mem_range.1 hi) (List.mem_range.1 hj) e)
    List.nodup_range

theorem nodup_hF (x0 y n : ℕ) : (hF x0 y n).Nodup :=
  nodup_map_range _ n (fun i j _ _ e => by simp only [Prod.mk.injEq] at e; omega)
theorem nodup_vF (x y0 n : ℕ) : (vF x y0 n).Nodup :=
  nodup_map_range _ n (fun i j _ _ e => by simp only [Prod.mk.injEq] at e; omega)
theorem nodup_hB (x0 y n : ℕ) (h : n ≤ x0 + 1) : (hB x0 y n).Nodup :=
  nodup_map_range _ n (fun i j hi hj e => by simp only [Prod.mk.injEq] at e; omega)
theorem nodup_vB (x y0 n : ℕ) (h : n ≤ y0 + 1) : (vB x y0 n).Nodup :=
  nodup_map_range _ n (fun i j hi hj e => by simp only [Prod.mk.injEq] at e; omega)

theorem length_hF (x0 y n : ℕ) : (hF x0 y n).length = n := by simp [hF]
theorem length_hB (x0 y n : ℕ) : (hB x0 y n).length = n := by simp [hB]
theorem length_vF (x y0 n : ℕ) : (vF x y0 n).length = n := by simp [vF]
theorem length_vB (x y0 n : ℕ) : (vB x y0 n).length = n := by simp [vB]

theorem head_map_range (f : ℕ → ℕ × ℕ) (n : ℕ) (h : 0 < n) : ((List.range n).map f).head? = some (f 0) := by
  rcases n with _ | n
  · omega
  · rw [List.range_succ_eq_map]; simp

theorem last_map_range (f : ℕ → ℕ × ℕ) (n : ℕ) (h : 0 < n) :
    ((List.range n).map f).getLast? = some (f (n - 1)) := by
  rw [List.getLast?_map, List.getLast?_range]
  rcases n with _ | n
  · omega
  · simp

end PlanarHC

-- ===== Layout =====

set_option linter.unusedSectionVars false
namespace PlanarHC
namespace PCNF
open Runs
variable (F : PCNF)

/-! ### global geometry -/

def XS : ℕ := 4
def YTop : ℕ := 1
/-- top track row of line `q` -/
def ay (q : ℕ) : ℕ := 3 + 6 * q
def Yb : ℕ := ay F.NN
def Zb : ℕ := F.Yb + 2 * F.NN
def cntLt (c : ℕ) : ℕ := ((List.range F.NN).filter (fun q => decide (F.col q < c))).length
/-- left edge of literal column `c` -/
def Xc (c : ℕ) : ℕ := 10 + 32 * F.cntLt c + 8 * c
def XR : ℕ := F.Xc F.CC + 2
/-- x-coordinate of channel `ι` -/
def Xch (ι : ℕ) : ℕ := F.Xc (F.chC ι) + 8 * F.chP ι + 4
/-- the ∩-chain legs of column `c` sit at `Lc c` and `Lc c + 1` -/
def Lc (c : ℕ) : ℕ := F.Xc c + 16 * F.DD c
/-- next line crossing channel `ι` below line `q` -/
def nextC (q ι : ℕ) : Option ℕ := minIn (fun q2 => F.crossesB q2 ι) (q + 1) F.NN
/-- row where the vertical wire below crossing `(q, ι)` ends -/
def yEnd (q ι : ℕ) : ℕ := match F.nextC q ι with | some q2 => ay q2 | none => F.Yb - 1

/-! ### ladder geometry of line `q` -/

/-- start of the ladder `(q, κ)`: last crossing before it (or the slot) -/
def lstart (q κ : ℕ) : Option ℕ := F.lastX q (F.kappaIdx κ)
def startX (q κ : ℕ) : ℕ := match F.lstart q κ with | some ι' => F.Xch ι' | none => XS
def startDown (q κ : ℕ) : Bool := match F.lstart q κ with | some ι' => F.down ι' | none => false
/-- the row of `x_k` / `y_k` (`k = 1..4`) of ladder `(q, κ)` -/
def rowx (q κ k : ℕ) : ℕ := if F.startDown q κ then ay q + (k - 1) else ay q + 3 - (k - 1)

/-! ### wire lengths and positions -/

/-- corner wire of the final ladder (forward direction: from the start to the vertical end) -/
def cornerPre (q k : ℕ) : List (ℕ × ℕ) :=
  match F.lstart q 0 with
  | some _ => []
  | none => if k = 1 then [(XS + 1, ay q + 2)] else if k = 4 then [(XS + 1, ay q + 1)] else []
def cornerXs (q k : ℕ) : ℕ :=
  match F.lstart q 0 with
  | some ι' => F.Xch ι' + 1
  | none => if k = 1 ∨ k = 4 then XS + 1 else XS + 2
def vcIn (t : ℕ) : ℕ := if t = 0 then F.XR - 1 else F.Lc (F.portCol ((t - 1) / 2) ((t - 1) % 2))
def vcOut (t : ℕ) : ℕ := if t = 2 * F.n then XS + 1 else F.Lc (F.portCol (t / 2) (t % 2)) + 1

/-! ### wires as point lists -/

/-- forward corner wire of the final ladder's `x_k` -/
def cornerList (q k : ℕ) : List (ℕ × ℕ) :=
  let Xr := F.Xch (F.rungCh q (k - 1))
  let y := F.rowx q 0 k
  let xs := F.cornerXs q k
  F.cornerPre q k ++ hF xs y (Xr - xs + 1) ++ vF Xr (y + 1) (F.yEnd q (F.rungCh q (k - 1)) - y)

/-- forward funnel wire of the final ladder's `y_k` -/
def funList (q k : ℕ) : List (ℕ × ℕ) :=
  let ch := F.rungCh q (k - 1)
  let D := F.DD (F.col q)
  let pos := F.chP ch
  let L := F.Lc (F.col q)
  if pos < 2 * D then
    vF (F.Xch ch) F.Yb (F.Zb - pos - F.Yb + 1) ++ hF (F.Xch ch + 1) (F.Zb - pos) (L - F.Xch ch)
  else
    vF (F.Xch ch) F.Yb (F.Zb - (4 * D - 1 - pos) - F.Yb + 1) ++
      hB (F.Xch ch - 1) (F.Zb - (4 * D - 1 - pos)) (F.Xch ch - 1 - (L + 1) + 1)

def wlist : Code → List (ℕ × ℕ)
  | (0, t, _, _) => hB (F.vcIn t) (F.Zb + 1) (F.vcIn t - F.vcOut t + 1)
  | (1, p, _, _) =>
      if p < F.NN then
        let yin := if 1 ≤ p then ay (F.NN - p) + 1 else F.Zb + 1
        vB XS yin (yin - (ay (F.NN - 1 - p) + 2) + 1)
      else vB XS (ay 0 + 1) (ay 0 + 1 - YTop + 1) ++ hF (XS + 1) YTop (F.XR - XS) ++
        vF F.XR (YTop + 1) (F.Zb + 1 - YTop)
  | (2, j, k, _) =>
      let q := F.NN - 1 - (j * F.M + k)
      if 1 ≤ k then [(XS - 1, ay q + 2)] ++ vF (XS - 2) (ay q + 2) (ay (q + 1) - 1 - (ay q + 2) + 1)
      else [(XS - 1, ay q + 2), (XS - 2, ay q + 2)] ++
        vB (XS - 3) (ay q + 2) (ay q + 2 - ay (F.NN - 1 - (j * F.M + F.M - 1)) + 1)
  | (3, j, k, _) =>
      let aa := ay (F.NN - 1 - (j * F.M + k))
      [(XS - 2, aa), (XS - 2, aa + 1), (XS - 1, aa + 1)]
  | (4, i, _, x) =>
      let L := F.Lc (2 * (F.n - 1 - i) + 1)
      let Lp := F.Lc (2 * (F.n - 1 - i))
      let z := F.Zb
      if x = 0 then [(L + 1, z + 2)] ++ vF (L + 2) (z + 2) 4 ++ hB (L + 1) (z + 5) (L + 1 - (Lp + 2) + 1)
      else if x = 4 then hB (Lp + 1) (z + 5) 3 ++ vB (Lp - 1) (z + 4) 3 ++ [(Lp, z + 2)]
      else if x = 1 then [(L, z + 4), (L + 1, z + 4), (L + 1, z + 3)]
      else if x = 5 then [(Lp, z + 3)] ++ hF Lp (z + 4) (L - 1 - Lp + 1)
      else if x = 2 then hB L (z + 3) (L - (Lp + 4) + 1)
      else if x = 6 then hB (Lp + 3) (z + 3) 3
      else if x = 3 then hF (L - 2) (z + 2) 3
      else hF (Lp + 1) (z + 2) (L - 3 - (Lp + 1) + 1)
  | (5, q, κ, x) =>
      if κ = 0 then
        (if x < 4 then
          (if x = 1 ∨ x = 3 then (F.cornerList q (x + 1)).reverse else F.cornerList q (x + 1))
         else
          (if x = 5 ∨ x = 7 then (F.funList q (x - 3)).reverse else F.funList q (x - 3)))
      else
        let Xe := F.Xch (κ - 1)
        let slot := (F.lstart q κ).isNone
        let Xp := F.startX q κ
        let aa := ay q
        let row := F.rowx q κ ((x % 4) + 1)
        if x = 0 then (if slot then [(XS + 1, aa + 2), (XS + 1, aa + 3)] ++ hF (XS + 2) (aa + 3) (Xe - 4 - (XS + 2) + 1)
            else hF (Xp + 1) row (Xe - 4 - (Xp + 1) + 1))
        else if x = 2 then (if slot then hF (XS + 2) (aa + 1) (Xe - 4 - (XS + 2) + 1)
            else hF (Xp + 1) row (Xe - 4 - (Xp + 1) + 1))
        else if x = 4 ∨ x = 6 then hF (Xe - 3) row 3
        else if x = 5 then hB (Xe - 1) row (Xe - 1 - (if slot then XS + 5 else Xp + 4) + 1)
        else if x = 7 then hB (Xe - 1) row (Xe - 1 - (if slot then XS + 3 else Xp + 4) + 1)
        else if x = 1 then (if slot then hB (XS + 4) (aa + 2) 3 else hB (Xp + 3) row 3)
        else (if slot then [(XS + 2, aa), (XS + 1, aa), (XS + 1, aa + 1)] else hB (Xp + 3) row 3)
  | (6, q, ι, _) =>
      if F.down ι then vF (F.Xch ι) (ay q + 3) (F.yEnd q ι - (ay q + 3) + 1)
      else vB (F.Xch ι) (F.yEnd q ι) (F.yEnd q ι - (ay q + 3) + 1)
  | _ => []

end PCNF
end PlanarHC

-- ===== LayoutLem =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
namespace PCNF
variable (F : PCNF)

/-! ### monotonicity of the column geometry -/

theorem cntLt_succ (c : ℕ) : F.cntLt (c + 1) = F.cntLt c + F.DD c := by
  unfold cntLt DD cnt
  induction F.NN with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
      List.filter_nil]
    rw [ih]
    by_cases h1 : F.col m < c
    · have h2 : F.col m < c + 1 := by omega
      have h3 : (F.col m == c) = false := by simp; omega
      simp [h1, h2, h3]; omega
    · by_cases h3 : F.col m = c
      · have h2 : F.col m < c + 1 := by omega
        have h3' : (F.col m == c) = true := by simp [h3]
        simp [h1, h2, h3']; omega
      · have h2 : ¬ F.col m < c + 1 := by omega
        have h3' : (F.col m == c) = false := by simp [h3]
        simp [h1, h2, h3']

theorem Xc_succ (c : ℕ) : F.Xc (c + 1) = F.Xc c + 32 * F.DD c + 8 := by
  unfold Xc; rw [F.cntLt_succ]; ring

theorem Xc_le (c c' : ℕ) (h : c < c') : F.Xc c + 32 * F.DD c + 8 ≤ F.Xc c' := by
  induction h with
  | refl => rw [F.Xc_succ]
  | step _ ih => rw [F.Xc_succ]; omega

theorem Xc_mono (c c' : ℕ) (h : c ≤ c') : F.Xc c ≤ F.Xc c' := by
  rcases Nat.lt_or_ge c c' with h1 | h1
  · have := F.Xc_le c c' h1; omega
  · have : c = c' := by omega
    rw [this]

def valid (ι : ℕ) : Prop := F.chC ι < F.CC ∧ F.chP ι < 4 * F.DD (F.chC ι)

theorem crosses_valid (q ι : ℕ) (h : F.crossesB q ι = true) : F.valid ι := by
  rw [crossesB_iff] at h
  refine ⟨?_, h.2.2.1⟩
  unfold chC II at *
  rw [Nat.div_lt_iff_lt_mul (by unfold WW; have := h.1; omega)]
  omega

theorem Xch_bounds (ι : ℕ) (h : F.valid ι) :
    F.Xc (F.chC ι) + 4 ≤ F.Xch ι ∧ F.Xch ι + 4 ≤ F.Xc (F.chC ι) + 32 * F.DD (F.chC ι) := by
  unfold Xch; obtain ⟨-, h2⟩ := h; omega

theorem chC_chP (ι : ℕ) : F.chC ι * F.WW + F.chP ι = ι := by
  unfold chC chP; exact Nat.div_add_mod' ι F.WW

theorem Xch_lt (ι1 ι2 : ℕ) (h1 : F.valid ι1) (h2 : F.valid ι2) (h : ι1 < ι2) :
    F.Xch ι1 + 8 ≤ F.Xch ι2 := by
  have e1 := F.chC_chP ι1
  have e2 := F.chC_chP ι2
  have hp1 : F.chP ι1 < F.WW := by have := F.DD_le (F.chC ι1); have := h1.2; unfold WW; omega
  have hp2 : F.chP ι2 < F.WW := by have := F.DD_le (F.chC ι2); have := h2.2; unfold WW; omega
  rcases Nat.lt_or_ge (F.chC ι1) (F.chC ι2) with hc | hc
  · have := F.Xc_le _ _ hc
    have b1 := F.Xch_bounds ι1 h1
    have b2 := F.Xch_bounds ι2 h2
    omega
  · have hc' : F.chC ι1 = F.chC ι2 := by
      by_contra hne
      have : F.chC ι2 < F.chC ι1 := by omega
      have : F.chC ι2 * F.WW + F.WW ≤ F.chC ι1 * F.WW := by
        have := Nat.mul_le_mul_right F.WW (show F.chC ι2 + 1 ≤ F.chC ι1 by omega); rw [Nat.add_mul] at this
        omega
      omega
    have : F.chP ι1 < F.chP ι2 := by
      have : F.chC ι1 * F.WW = F.chC ι2 * F.WW := by rw [hc']
      omega
    unfold Xch; rw [hc']; omega

theorem Xch_inj (ι1 ι2 : ℕ) (h1 : F.valid ι1) (h2 : F.valid ι2) (h : F.Xch ι1 = F.Xch ι2) : ι1 = ι2 := by
  rcases lt_trichotomy ι1 ι2 with h3 | h3 | h3
  · have := F.Xch_lt ι1 ι2 h1 h2 h3; omega
  · exact h3
  · have := F.Xch_lt ι2 ι1 h2 h1 h3; omega


/-! ### crossing pattern of a line -/

theorem chC_mk (c p : ℕ) (hp : p < F.WW) : F.chC (c * F.WW + p) = c := by
  unfold chC; rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, zero_add]

theorem chP_mk (c p : ℕ) (hp : p < F.WW) : F.chP (c * F.WW + p) = p := by
  unfold chP; rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]

theorem cnt_le_DD (c q : ℕ) (hq : q ≤ F.NN) : F.cnt c q ≤ F.DD c := F.cnt_mono c hq

theorem crosses_cp (q c p : ℕ) (hc : c < F.CC) (hp : p < 4 * F.DD c) :
    F.crossesB q (c * F.WW + p) = true ↔ q < F.NN ∧
      ((c < F.col q ∧ (p < 2 * F.cnt c q ∨ 4 * F.DD c - 2 * F.cnt c q ≤ p)) ∨
       (c = F.col q ∧ p < 2 * F.cnt c q)) := by
  have hW : p < F.WW := by have := F.DD_le c; unfold WW; omega
  rw [crossesB_iff, F.chC_mk c p hW, F.chP_mk c p hW]
  have hII : c * F.WW + p < F.II := by
    unfold II
    have := Nat.mul_le_mul_right F.WW (show c + 1 ≤ F.CC by omega); rw [Nat.add_mul] at this; omega
  constructor
  · rintro ⟨hq, -, -, hb, hcol⟩
    have hd := F.cnt_le_DD c q (by omega)
    refine ⟨hq, ?_⟩
    unfold bund at hb; unfold rng at hcol
    rw [F.chC_mk c p hW, F.chP_mk c p hW] at hb hcol
    split_ifs at hb hcol with h1 <;> omega
  · rintro ⟨hq, h⟩
    have hd := F.cnt_le_DD c q (by omega)
    refine ⟨hq, hII, hp, ?_, ?_⟩
    · unfold bund; rw [F.chC_mk c p hW, F.chP_mk c p hW]; split_ifs <;> omega
    · unfold rng; rw [F.chC_mk c p hW, F.chP_mk c p hW]; split_ifs <;> omega

theorem down_iff_even (ι : ℕ) (h : F.valid ι) : F.down ι = true ↔ F.chP ι % 2 = 0 := by
  rw [F.down_iff]; unfold rng; obtain ⟨-, h2⟩ := h
  split_ifs <;> omega


theorem valid_WW (ι : ℕ) (h : F.valid ι) : F.chP ι < F.WW := by
  have := F.DD_le (F.chC ι); have := h.2; unfold WW; omega

theorem chC_le_of_lt (ι1 ι2 : ℕ) (h : ι1 ≤ ι2) : F.chC ι1 ≤ F.chC ι2 := by
  unfold chC; exact Nat.div_le_div_right h

theorem crosses_col_le (q ι : ℕ) (h : F.crossesB q ι = true) : F.chC ι ≤ F.col q := by
  rw [crossesB_iff] at h; omega

/-- the channel index of `(c, p)` -/
theorem mk_lt_of (c p ι : ℕ) (hc : c = F.chC ι) (hp : p < F.chP ι) : c * F.WW + p < ι := by
  have := F.chC_chP ι; subst hc; omega

theorem cross_first (q ι : ℕ) (hc : F.crossesB q ι = true) (hl : F.lastX q ι = none) :
    F.chP ι = 0 := by
  have hv := F.crosses_valid q ι hc
  rw [F.lastX_none] at hl
  by_contra hp
  have hv2 := hv.2
  have e := F.chC_chP ι
  have hW := F.valid_WW ι hv
  have hc' := (F.crosses_cp q (F.chC ι) (F.chP ι) hv.1 hv.2).1 (by rw [e]; exact hc)
  have h0 := (F.crosses_cp q (F.chC ι) 0 hv.1 (by have := hv.2; omega)).2 ⟨hc'.1, by
    rcases hc'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨h1, Or.inl ?_⟩
      have hd := F.cnt_le_DD (F.chC ι) q (by omega)
      rcases h2 with h2 | h2 <;> omega
    · right; exact ⟨h1, by omega⟩⟩
  rw [hl (F.chC ι * F.WW + 0) (by omega)] at h0; exact absurd h0 (by simp)

theorem cross_alt_cp (q c p c' p' : ℕ) (hcC : c < F.CC) (hpD : p < 4 * F.DD c)
    (hcC' : c' < F.CC) (hpD' : p' < 4 * F.DD c')
    (hc : F.crossesB q (c * F.WW + p) = true) (hc' : F.crossesB q (c' * F.WW + p') = true)
    (hlt : c' * F.WW + p' < c * F.WW + p)
    (hno : ∀ x, c' * F.WW + p' < x → x < c * F.WW + p → F.crossesB q x = false) :
    p' % 2 ≠ p % 2 := by
  have hWW : F.WW = 4 * F.NN := rfl
  have hDc := F.DD_le c
  have hDc' := F.DD_le c'
  have hW : p < F.WW := by omega
  have hW' : p' < F.WW := by omega
  have hcp := (F.crosses_cp q c p hcC hpD).1 hc
  have hcp' := (F.crosses_cp q c' p' hcC' hpD').1 hc'
  have hdq := F.cnt_le_DD c q (by omega)
  have hdq' := F.cnt_le_DD c' q (by omega)
  have hcol := F.crosses_col_le q _ hc
  have hcol0 := F.crosses_col_le q _ hc'
  rw [F.chC_mk c p hW] at hcol
  rw [F.chC_mk c' p' hW'] at hcol0
  have hcc : c' ≤ c := by
    by_contra h
    have := Nat.mul_le_mul_right F.WW (show c + 1 ≤ c' by omega); rw [Nat.add_mul] at this
    omega
  have hcr : ∀ x, x < 4 * F.DD c → F.crossesB q (c * F.WW + x) = true →
      c' * F.WW + p' < c * F.WW + x → x < p → False := by
    intro x hx h1 h2 h3
    rw [hno _ h2 (by omega)] at h1; exact absurd h1 (by simp)
  rcases Nat.lt_or_ge c' c with hlc | hlc
  · have hsep := Nat.mul_le_mul_right F.WW (show c' + 1 ≤ c by omega)
    rw [Nat.add_mul] at hsep
    have hcol' : c' < F.col q := by omega
    have hp0 : p = 0 := by
      by_contra hp
      apply hcr 0 (by omega) ?_ (by omega) (by omega)
      refine (F.crosses_cp q c 0 hcC (by omega)).2 ⟨hcp.1, ?_⟩
      rcases hcp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; refine ⟨h1, Or.inl ?_⟩; rcases h2 with h2 | h2 <;> omega
      · right; exact ⟨h1, by omega⟩
    have hp' : p' = 4 * F.DD c' - 1 := by
      by_contra hp
      have hlast : F.crossesB q (c' * F.WW + (4 * F.DD c' - 1)) = true :=
        (F.crosses_cp q c' _ hcC' (by omega)).2 ⟨hcp'.1, Or.inl ⟨hcol', Or.inr (by
          rcases hcp'.2 with ⟨-, h2⟩ | ⟨h1, -⟩
          · rcases h2 with h2 | h2 <;> omega
          · omega)⟩⟩
      rw [hno (c' * F.WW + (4 * F.DD c' - 1)) (by omega) (by omega)] at hlast
      exact absurd hlast (by simp)
    rw [hp0, hp']; omega
  · have hceq : c' = c := by omega
    subst hceq
    have hpp : p' < p := by omega
    intro hpar
    rcases Nat.lt_or_ge (p' + 1) p with h1 | h1
    · rcases hcp.2 with ⟨hcl, h2 | h2⟩ | ⟨hcl, h2⟩
      · exact hcr (p - 1) (by omega) ((F.crosses_cp q c' _ hcC (by omega)).2
          ⟨hcp.1, Or.inl ⟨hcl, Or.inl (by omega)⟩⟩) (by omega) (by omega)
      · by_cases hb : 4 * F.DD c' - 2 * F.cnt c' q < p
        · exact hcr (p - 1) (by omega) ((F.crosses_cp q c' _ hcC (by omega)).2
            ⟨hcp.1, Or.inl ⟨hcl, Or.inr (by omega)⟩⟩) (by omega) (by omega)
        · rcases hcp'.2 with ⟨-, h3 | h3⟩ | ⟨h3, -⟩
          · by_cases hq' : p' + 1 < 2 * F.cnt c' q
            · exact hcr (2 * F.cnt c' q - 1) (by omega) ((F.crosses_cp q c' _ hcC (by omega)).2
                ⟨hcp.1, Or.inl ⟨hcl, Or.inl (by omega)⟩⟩) (by omega) (by omega)
            · omega
          · omega
          · omega
      · exact hcr (p - 1) (by omega) ((F.crosses_cp q c' _ hcC (by omega)).2
          ⟨hcp.1, Or.inr ⟨hcl, by omega⟩⟩) (by omega) (by omega)
    · omega

theorem cross_alt (q ι ι' : ℕ) (hc : F.crossesB q ι = true) (hl : F.lastX q ι = some ι') :
    F.chP ι' % 2 ≠ F.chP ι % 2 := by
  obtain ⟨hlt, hc', hno⟩ := (F.lastX_spec q ι ι').1 hl
  have hv := F.crosses_valid q ι hc
  have hv' := F.crosses_valid q ι' hc'
  have e := F.chC_chP ι
  have e' := F.chC_chP ι'
  refine F.cross_alt_cp q (F.chC ι) (F.chP ι) (F.chC ι') (F.chP ι') hv.1 hv.2 hv'.1 hv'.2
    (by rw [e]; exact hc) (by rw [e']; exact hc') (by rw [e, e']; exact hlt) ?_
  intro x h1 h2; rw [e'] at h1; rw [e] at h2; exact hno x h1 h2

theorem cross_last (q ι' : ℕ) (hl : F.lastX q F.II = some ι') : F.chP ι' % 2 = 1 := by
  obtain ⟨hlt, hc', hno⟩ := (F.lastX_spec q F.II ι').1 hl
  have hv' := F.crosses_valid q ι' hc'
  have hv'2 := hv'.2
  have e' := F.chC_chP ι'
  have hW' := F.valid_WW ι' hv'
  set c' := F.chC ι'
  set p' := F.chP ι'
  have hcp' := (F.crosses_cp q c' p' hv'.1 hv'.2).1 (by rw [e']; exact hc')
  have hdq' := F.cnt_le_DD c' q (by omega)
  have hII : ∀ x, x < 4 * F.DD c' → c' * F.WW + x < F.II := by
    intro x hx
    unfold II
    have := Nat.mul_le_mul_right F.WW (show c' + 1 ≤ F.CC by have := hv'.1; omega)
    rw [Nat.add_mul] at this
    have := F.DD_le c'; unfold WW at *; omega
  rcases hcp'.2 with ⟨hcol, h2⟩ | ⟨hcol, h2⟩
  · by_contra hpar
    have hp : p' < 4 * F.DD c' - 1 := by have := hv'.2; omega
    have hlast := (F.crosses_cp q c' (4 * F.DD c' - 1) hv'.1 (by have := hv'.2; omega)).2
      ⟨hcp'.1, Or.inl ⟨hcol, Or.inr (by rcases h2 with h2 | h2 <;> omega)⟩⟩
    rw [hno _ (by omega) (hII _ (by have := hv'.2; omega))] at hlast; exact absurd hlast (by simp)
  · by_contra hpar
    have hp : p' + 1 < 2 * F.cnt c' q := by omega
    have hlast := (F.crosses_cp q c' (2 * F.cnt c' q - 1) hv'.1 (by omega)).2
      ⟨hcp'.1, Or.inr ⟨hcol, by omega⟩⟩
    rw [hno _ (by omega) (hII _ (by omega))] at hlast; exact absurd hlast (by simp)

end PCNF
end PlanarHC

-- ===== LayoutWire =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
namespace PCNF
open Runs
variable (F : PCNF)

/-- the local wire properties -/
def wireOK (l : List (ℕ × ℕ)) : Prop := 3 ≤ l.length ∧ List.IsChain gadj l ∧ l.Nodup

theorem Lc_gap (c : ℕ) : F.Lc c + 16 * F.DD c + 8 + 16 * F.DD (c + 1) = F.Lc (c + 1) := by
  unfold Lc; rw [F.Xc_succ]; ring

theorem Xc_ge (c : ℕ) : 10 ≤ F.Xc c := by unfold Xc; omega

theorem portCol_succ (t : ℕ) (ht : t + 1 < 2 * F.n) :
    F.portCol ((t + 1 - 1) / 2) ((t + 1 - 1) % 2) = F.portCol (t / 2) (t % 2) + 0 ∧
    F.portCol ((t + 1) / 2) ((t + 1) % 2) + 1 = F.portCol (t / 2) (t % 2) := by
  unfold portCol
  constructor
  · simp
  · rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have h1 : (k + k + 1) / 2 = k := by omega
      have h2 : (k + k + 1) % 2 = 1 := by omega
      have h3 : (k + k) / 2 = k := by omega
      have h4 : (k + k) % 2 = 0 := by omega
      rw [h1, h2, h3, h4]; simp
    · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1 + 1) % 2 = 0 := by omega
      have h3 : (2 * k + 1) / 2 = k := by omega
      have h4 : (2 * k + 1) % 2 = 1 := by omega
      rw [h1, h2, h3, h4]; simp; omega

theorem XS_eq : XS = 4 := rfl
theorem YTop_eq : YTop = 1 := rfl

theorem vc_gap (t : ℕ) (ht : t ≤ 2 * F.n) : F.vcOut t + 2 ≤ F.vcIn t := by
  have hXS := XS_eq
  unfold vcIn vcOut
  by_cases h0 : t = 0
  · subst h0
    simp only [if_true]
    by_cases hn : 0 = 2 * F.n
    · rw [if_pos hn]; unfold XR; have := F.Xc_ge F.CC; omega
    · rw [if_neg hn]
      have hc : F.portCol 0 0 + 1 = F.CC := by unfold portCol CC; simp; omega
      simp only [Nat.zero_div, Nat.zero_mod]
      unfold XR Lc; rw [← hc, F.Xc_succ]; omega
  · rw [if_neg h0]
    by_cases hn : t = 2 * F.n
    · rw [if_pos hn]
      have : F.portCol ((t - 1) / 2) ((t - 1) % 2) = 0 := by
        unfold portCol; subst hn
        have h1 : (2 * F.n - 1) / 2 = F.n - 1 := by omega
        have h2 : (2 * F.n - 1) % 2 = 1 := by omega
        rw [h1, h2]; simp
      rw [this]; unfold Lc; have := F.Xc_ge 0; omega
    · rw [if_neg hn]
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      obtain ⟨e1, e2⟩ := F.portCol_succ s (by omega)
      rw [e1, ← e2, ← F.Lc_gap]; omega


/-! ### generic list facts -/

theorem chain_append {l1 l2 : List (ℕ × ℕ)} (h1 : List.IsChain gadj l1) (h2 : List.IsChain gadj l2)
    (hj : ∀ x ∈ l1.getLast?, ∀ y ∈ l2.head?, gadj x y) : List.IsChain gadj (l1 ++ l2) :=
  List.isChain_append.2 ⟨h1, h2, hj⟩

theorem nodup_append {l1 l2 : List (ℕ × ℕ)} (h1 : l1.Nodup) (h2 : l2.Nodup)
    (hd : ∀ a ∈ l1, ∀ b ∈ l2, a ≠ b) : (l1 ++ l2).Nodup :=
  List.nodup_append.2 ⟨h1, h2, fun a ha b hb e => hd a ha b hb e⟩

theorem wireOK_reverse {l : List (ℕ × ℕ)} (h : wireOK l) : wireOK l.reverse := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, ?_, List.nodup_reverse.2 h3⟩
  rw [List.isChain_reverse]
  exact h2.imp (fun a b hab => gadj_symm hab)

theorem head_hF (x0 y n : ℕ) (h : 0 < n) : (hF x0 y n).head? = some (x0, y) := by
  unfold hF; rw [head_map_range _ n h]; simp
theorem head_hB (x0 y n : ℕ) (h : 0 < n) : (hB x0 y n).head? = some (x0, y) := by
  unfold hB; rw [head_map_range _ n h]; simp
theorem head_vF (x y0 n : ℕ) (h : 0 < n) : (vF x y0 n).head? = some (x, y0) := by
  unfold vF; rw [head_map_range _ n h]; simp
theorem head_vB (x y0 n : ℕ) (h : 0 < n) : (vB x y0 n).head? = some (x, y0) := by
  unfold vB; rw [head_map_range _ n h]; simp
theorem last_hF (x0 y n : ℕ) (h : 0 < n) : (hF x0 y n).getLast? = some (x0 + (n - 1), y) := by
  unfold hF; rw [last_map_range _ n h]
theorem last_hB (x0 y n : ℕ) (h : 0 < n) : (hB x0 y n).getLast? = some (x0 - (n - 1), y) := by
  unfold hB; rw [last_map_range _ n h]
theorem last_vF (x y0 n : ℕ) (h : 0 < n) : (vF x y0 n).getLast? = some (x, y0 + (n - 1)) := by
  unfold vF; rw [last_map_range _ n h]
theorem last_vB (x y0 n : ℕ) (h : 0 < n) : (vB x y0 n).getLast? = some (x, y0 - (n - 1)) := by
  unfold vB; rw [last_map_range _ n h]

/-! ### base wires -/

theorem wireOK_vc (t : ℕ) (ht : t ≤ 2 * F.n) : wireOK (F.wlist (0, t, 0, 0)) := by
  have := F.vc_gap t ht
  simp only [wlist]
  exact ⟨by rw [length_hB]; omega, chain_hB _ _ _ (by omega), nodup_hB _ _ _ (by omega)⟩

theorem ay_eq (q : ℕ) : ay q = 3 + 6 * q := rfl

theorem wireOK_sv (p : ℕ) (hp : p ≤ F.NN) : wireOK (F.wlist (1, p, 0, 0)) := by
  have hXS := XS_eq; have hYT := YTop_eq
  simp only [wlist]
  by_cases hpN : p < F.NN
  · rw [if_pos hpN]
    have hZ : F.Zb = 3 + 6 * F.NN + 2 * F.NN := rfl
    have hy : ay (F.NN - 1 - p) + 2 + 3 < (if 1 ≤ p then ay (F.NN - p) + 1 else F.Zb + 1) + 1 := by
      split_ifs <;> simp only [ay_eq] <;> omega
    refine ⟨by rw [length_vB]; omega, chain_vB _ _ _ (by omega), nodup_vB _ _ _ (by omega)⟩
  · rw [if_neg hpN]
    have hXR : 12 ≤ F.XR := by unfold XR; have := F.Xc_ge F.CC; omega
    have hZ : F.Zb = 3 + 6 * F.NN + 2 * F.NN := rfl
    refine ⟨by simp only [List.length_append, length_vB, length_hF, length_vF]; omega, ?_, ?_⟩
    · have p1 : 0 < ay 0 + 1 - YTop + 1 := by simp [ay_eq]
      have p2 : 0 < F.XR - XS := by omega
      have p3 : 0 < F.Zb + 1 - YTop := by omega
      have p4 : ay 0 + 1 - YTop + 1 ≤ ay 0 + 1 + 1 := by simp [ay_eq]; omega
      refine chain_append (chain_append (chain_vB _ _ _ p4) (chain_hF _ _ _) ?_) (chain_vF _ _ _) ?_
      · rw [last_vB _ _ _ p1, head_hF _ _ _ p2]
        simp only [gadj, ay_eq, hXS, hYT, Option.mem_def, Option.some.injEq]
        rintro x rfl y rfl; omega
      · rw [List.getLast?_append_of_ne_nil _ (by
          rw [← List.length_pos_iff, length_hF]; omega), last_hF _ _ _ p2, head_vF _ _ _ p3]
        simp only [gadj, hXS, hYT, Option.mem_def, Option.some.injEq]
        rintro x rfl y rfl; omega
    · refine nodup_append (nodup_append (nodup_vB _ _ _ (by simp [ay_eq]; omega)) (nodup_hF _ _ _) ?_)
        (nodup_vF _ _ _) ?_
      · intro a ha b hb e; subst e
        rw [mem_vB _ _ _ (by simp [ay_eq]; omega)] at ha; rw [mem_hF] at hb; omega
      · intro a ha b hb e; subst e
        rw [List.mem_append, mem_vB _ _ _ (by simp [ay_eq]; omega), mem_hF] at ha
        rw [mem_vF] at hb; omega


theorem slot_lt (j k : ℕ) (hj : j < F.J) (hk : k < F.M) : j * F.M + k < F.NN := by
  unfold NN; have := Nat.mul_le_mul_right F.M (show j + 1 ≤ F.J by omega); rw [Nat.add_mul] at this
  omega

theorem wireOK_ev (j k : ℕ) : wireOK (F.wlist (3, j, k, 0)) := by
  have hXS := XS_eq
  simp only [wlist]
  refine ⟨by simp, ?_, ?_⟩
  · simp [gadj]; omega
  · simp; omega

theorem wireOK_dv (j k : ℕ) (hj : j < F.J) (hk : k < F.M) : wireOK (F.wlist (2, j, k, 0)) := by
  have hXS := XS_eq
  have hs := F.slot_lt j k hj hk
  simp only [wlist]
  by_cases hk1 : 1 ≤ k
  · rw [if_pos hk1]
    have hn : ay (F.NN - 1 - (j * F.M + k) + 1) - 1 - (ay (F.NN - 1 - (j * F.M + k)) + 2) + 1 = 4 := by
      simp only [ay_eq]; omega
    rw [hn]
    refine ⟨by simp [length_vF], chain_append (by simp) (chain_vF _ _ _) ?_, nodup_append (by simp)
      (nodup_vF _ _ _) ?_⟩
    · rw [head_vF _ _ _ (by omega)]; simp [gadj]; omega
    · intro a ha b hb e; subst e; simp only [List.mem_singleton] at ha; subst ha
      rw [mem_vF] at hb; simp at hb; omega
  · rw [if_neg hk1]
    have hk0 : k = 0 := by omega
    subst hk0
    have hq : F.NN - 1 - (j * F.M + F.M - 1) ≤ F.NN - 1 - (j * F.M + 0) := by omega
    have hay := ay_eq (F.NN - 1 - (j * F.M + 0))
    have hay2 := ay_eq (F.NN - 1 - (j * F.M + F.M - 1))
    have hlen : ay (F.NN - 1 - (j * F.M + 0)) + 2 - ay (F.NN - 1 - (j * F.M + F.M - 1)) + 1 ≤
        ay (F.NN - 1 - (j * F.M + 0)) + 2 + 1 := by omega
    refine ⟨by simp only [List.length_append, length_vB]; simp; omega,
      chain_append (by simp [gadj]; omega) (chain_vB _ _ _ hlen) ?_,
      nodup_append (by simp; omega) (nodup_vB _ _ _ hlen) ?_⟩
    · rw [head_vB _ _ _ (by omega)]; simp [gadj]; omega
    · intro a ha b hb e; subst e
      rw [mem_vB _ _ _ hlen] at hb
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp at hb <;> omega


theorem Lc_ge (c : ℕ) : 10 ≤ F.Lc c := by unfold Lc; have := F.Xc_ge c; omega

theorem wireOK_P (i x : ℕ) (hx : x < 8) : wireOK (F.wlist (4, i, 0, x)) := by
  have hg := F.Lc_gap (2 * (F.n - 1 - i))
  have hl := F.Lc_ge (2 * (F.n - 1 - i))
  set L := F.Lc (2 * (F.n - 1 - i) + 1) with hL
  set Lp := F.Lc (2 * (F.n - 1 - i)) with hLp
  set z := F.Zb
  simp only [wlist]
  rw [← hL, ← hLp]
  interval_cases x <;> simp only [show (0:ℕ) = 0 from rfl, if_true, if_false,
    show (1:ℕ) ≠ 0 by omega, show (2:ℕ) ≠ 0 by omega, show (3:ℕ) ≠ 0 by omega,
    show (4:ℕ) ≠ 0 by omega, show (5:ℕ) ≠ 0 by omega, show (6:ℕ) ≠ 0 by omega, show (7:ℕ) ≠ 0 by omega,
    show (1:ℕ) ≠ 4 by omega, show (2:ℕ) ≠ 4 by omega, show (3:ℕ) ≠ 4 by omega, show (5:ℕ) ≠ 4 by omega,
    show (6:ℕ) ≠ 4 by omega, show (7:ℕ) ≠ 4 by omega, show (2:ℕ) ≠ 1 by omega, show (3:ℕ) ≠ 1 by omega,
    show (5:ℕ) ≠ 1 by omega, show (6:ℕ) ≠ 1 by omega, show (7:ℕ) ≠ 1 by omega, show (2:ℕ) ≠ 5 by omega,
    show (3:ℕ) ≠ 5 by omega, show (6:ℕ) ≠ 5 by omega, show (7:ℕ) ≠ 5 by omega, show (3:ℕ) ≠ 2 by omega,
    show (6:ℕ) ≠ 2 by omega, show (7:ℕ) ≠ 2 by omega, show (3:ℕ) ≠ 6 by omega, show (7:ℕ) ≠ 6 by omega,
    show (7:ℕ) ≠ 3 by omega]
  · -- x1
    refine ⟨by simp only [List.length_append, length_vF, length_hB]; simp; omega, ?_, ?_⟩
    · refine chain_append (chain_append (by simp) (chain_vF _ _ _) ?_) (chain_hB _ _ _ (by omega)) ?_
      · rw [head_vF _ _ _ (by omega)]; simp [gadj]
      · rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_vF]; omega),
          last_vF _ _ _ (by omega), head_hB _ _ _ (by omega)]; simp [gadj]
    · refine nodup_append (nodup_append (by simp) (nodup_vF _ _ _) ?_) (nodup_hB _ _ _ (by omega)) ?_
      · intro a ha b hb e; subst e; simp at ha; subst ha; rw [mem_vF] at hb; simp at hb
      · intro a ha b hb e; subst e
        rw [mem_hB _ _ _ (by omega)] at hb
        simp only [List.mem_append, List.mem_singleton, mem_vF] at ha
        rcases ha with rfl | ha <;> simp at hb <;> omega
  · -- x2
    refine ⟨by simp, by simp [gadj], by simp⟩
  · -- x3
    exact ⟨by rw [length_hB]; omega, chain_hB _ _ _ (by omega), nodup_hB _ _ _ (by omega)⟩
  · -- x4
    exact ⟨by rw [length_hF], chain_hF _ _ _, nodup_hF _ _ _⟩
  · -- y1
    refine ⟨by simp only [List.length_append, length_vB, length_hB]; simp, ?_, ?_⟩
    · refine chain_append (chain_append (chain_hB _ _ _ (by omega)) (chain_vB _ _ _ (by omega)) ?_)
        (by simp) ?_
      · rw [last_hB _ _ _ (by omega), head_vB _ _ _ (by omega)]; simp [gadj]
      · rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_vB]; omega),
          last_vB _ _ _ (by omega)]; simp [gadj]; omega
    · refine nodup_append (nodup_append (nodup_hB _ _ _ (by omega)) (nodup_vB _ _ _ (by omega)) ?_)
        (by simp) ?_
      · intro a ha b hb e; subst e; rw [mem_hB _ _ _ (by omega)] at ha
        rw [mem_vB _ _ _ (by omega)] at hb; omega
      · intro a ha b hb e; subst e; simp only [List.mem_singleton] at hb; subst hb
        simp only [List.mem_append, mem_hB _ _ _ (show 3 ≤ Lp + 1 + 1 by omega),
          mem_vB _ _ _ (show 3 ≤ z + 4 + 1 by omega)] at ha
        rcases ha with h | h; · omega
        rw [mem_vB _ _ _ (by omega)] at h; dsimp only at h; omega
  · -- y2
    refine ⟨by simp only [List.length_append, length_hF]; simp; omega, chain_append (by simp)
      (chain_hF _ _ _) ?_, nodup_append (by simp) (nodup_hF _ _ _) ?_⟩
    · rw [head_hF _ _ _ (by omega)]; simp [gadj]
    · intro a ha b hb e; subst e; simp at ha; subst ha; rw [mem_hF] at hb; simp at hb
  · -- y3
    exact ⟨by rw [length_hB], chain_hB _ _ _ (by omega), nodup_hB _ _ _ (by omega)⟩
  · -- y4
    exact ⟨by rw [length_hF]; omega, chain_hF _ _ _, nodup_hF _ _ _⟩

theorem yEnd_ge (q ι : ℕ) (hq : q < F.NN) : ay q + 5 ≤ F.yEnd q ι := by
  unfold yEnd nextC
  rcases h : minIn (fun q2 => F.crossesB q2 ι) (q + 1) F.NN with _ | q2
  · simp only [Yb, ay_eq]; omega
  · rw [minIn_spec] at h; simp only [ay_eq]; omega

theorem yEnd_le (q ι : ℕ) : F.yEnd q ι ≤ F.Yb - 1 := by
  unfold yEnd nextC
  rcases h : minIn (fun q2 => F.crossesB q2 ι) (q + 1) F.NN with _ | q2
  · simp
  · rw [minIn_spec] at h; simp only [Yb, ay_eq]; omega

theorem wireOK_R (q ι : ℕ) (hc : F.crossesB q ι = true) : wireOK (F.wlist (6, q, ι, 0)) := by
  have hq := (F.crosses_lt q ι hc).1
  have h1 := F.yEnd_ge q ι hq
  simp only [wlist]
  split_ifs
  · exact ⟨by rw [length_vF]; omega, chain_vF _ _ _, nodup_vF _ _ _⟩
  · exact ⟨by rw [length_vB]; omega, chain_vB _ _ _ (by omega), nodup_vB _ _ _ (by omega)⟩


theorem wireOK_hF (x0 y n : ℕ) (h : 3 ≤ n) : wireOK (hF x0 y n) :=
  ⟨by rw [length_hF]; omega, chain_hF _ _ _, nodup_hF _ _ _⟩

theorem wireOK_hB (x0 y n : ℕ) (h : 3 ≤ n) (h2 : n ≤ x0 + 1) : wireOK (hB x0 y n) :=
  ⟨by rw [length_hB]; omega, chain_hB _ _ _ h2, nodup_hB _ _ _ h2⟩

theorem wireOK_pre2_hF (x y x' y' n : ℕ) (hn : 1 ≤ n) (hx : x' = x + 1) (hy : y' = y + 1) :
    wireOK ([(x, y), (x, y')] ++ hF x' y' n) := by
  subst hx hy
  refine ⟨by simp only [List.length_append, length_hF]; simp; omega,
    chain_append (by simp [gadj]) (chain_hF _ _ _) ?_, nodup_append (by simp) (nodup_hF _ _ _) ?_⟩
  · rw [head_hF _ _ _ (by omega)]; simp [gadj]
  · intro a ha b hb e; subst e; rw [mem_hF] at hb; simp at ha
    rcases ha with rfl | rfl <;> simp at hb <;> omega

theorem lstart_seg (q ι : ℕ) : F.lstart q (ι + 1) = F.lastX q ι := by
  simp [lstart, kappaIdx]

theorem wireOK_Lseg (q ι x : ℕ) (hc : F.crossesB q ι = true) (hx : x < 8) :
    wireOK (F.wlist (5, q, ι + 1, x)) := by
  have hv := F.crosses_valid q ι hc
  have hb := F.Xch_bounds ι hv
  have hXc := F.Xc_ge (F.chC ι)
  have hXS := XS_eq
  simp only [wlist, show ι + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
  rcases hs : F.lstart q (ι + 1) with _ | ι'
  · simp only [Option.isNone_none, if_true]
    interval_cases x <;> simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceAdd, true_or,
      or_true, or_false, false_or, OfNat.ofNat_ne_zero, one_ne_zero]
    all_goals first
      | exact wireOK_hF _ _ _ (by omega)
      | exact wireOK_hB _ _ _ (by omega) (by omega)
      | exact wireOK_pre2_hF _ _ _ _ _ (by omega) (by omega) (by omega)
      | (simp only [wireOK, hXS]; simp [gadj])
  · have hl := hs; rw [lstart_seg, lastX_spec] at hl
    have hv' := F.crosses_valid q ι' hl.2.1
    have h8 := F.Xch_lt ι' ι hv' hv hl.1
    simp only [Option.isNone_some, Bool.false_eq_true, if_false, startX, hs]
    interval_cases x <;> simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceAdd, true_or,
      or_true, or_false, false_or, OfNat.ofNat_ne_zero, one_ne_zero]
    all_goals first
      | exact wireOK_hF _ _ _ (by omega)
      | exact wireOK_hB _ _ _ (by omega) (by omega)
      | exact wireOK_pre2_hF _ _ _ _ _ (by omega) (by omega) (by omega)
      | (simp only [wireOK, hXS]; simp [gadj])


theorem rungCh_valid (q r : ℕ) (hq : q < F.NN) (hr : r < 4) : F.valid (F.rungCh q r) := by
  refine ⟨by rw [F.rungCh_chC q r hq hr]; exact F.col_lt q hq, ?_⟩
  rw [F.rungCh_chC q r hq hr, F.rungCh_chP q r hq hr]; exact rpos_lt _ _ _ (F.rank_lt_DD q hq) hr

theorem crosses_lt_rung (q ι' r : ℕ) (hq : q < F.NN) (hr : r < 4) (hc : F.crossesB q ι' = true) :
    ι' < F.rungCh q r := by
  have hv := F.crosses_valid q ι' hc
  have e := F.chC_chP ι'
  have hcl := F.crosses_col_le q ι' hc
  have hW := F.valid_WW ι' hv
  rcases Nat.lt_or_eq_of_le hcl with h | h
  · unfold rungCh
    have := Nat.mul_le_mul_right F.WW (show F.chC ι' + 1 ≤ F.col q by omega)
    rw [Nat.add_mul] at this; omega
  · have h' := (F.crosses_cp q (F.chC ι') (F.chP ι') hv.1 hv.2).1 (by rw [e]; exact hc)
    rcases h' with ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · omega
    · rw [← e]
      apply F.mk_lt_of _ _ _ (h.trans (F.rungCh_chC q r hq hr).symm)
      have := F.rank_lt_DD q hq
      rw [F.rungCh_chP q r hq hr]; rw [h] at h2; unfold rpos; split_ifs <;> omega

theorem wireOK_hv (xs y n Xr y' m : ℕ) (hm : 1 ≤ m) (hX : Xr + 1 = xs + n) (hlt : xs < Xr)
    (hy : y' = y + 1) : wireOK (hF xs y n ++ vF Xr y' m) := by
  subst hy
  refine ⟨by simp only [List.length_append, length_hF, length_vF]; omega,
    chain_append (chain_hF _ _ _) (chain_vF _ _ _) ?_, nodup_append (nodup_hF _ _ _) (nodup_vF _ _ _) ?_⟩
  · rw [last_hF _ _ _ (by omega), head_vF _ _ _ (by omega)]; simp [gadj]; omega
  · intro a ha b hb e; subst e; rw [mem_hF] at ha; rw [mem_vF] at hb; omega

theorem wireOK_phv (xs b y n Xr y' m : ℕ) (hm : 1 ≤ m) (hX : Xr + 1 = xs + n) (hlt : xs < Xr)
    (hy : y' = y + 1) (hb : b + 1 = y ∨ b = y + 1) :
    wireOK ([(xs, b)] ++ hF xs y n ++ vF Xr y' m) := by
  obtain ⟨h1, h2, h3⟩ := wireOK_hv xs y n Xr y' m hm hX hlt hy
  rw [List.append_assoc]
  refine ⟨by simp only [List.length_append, List.length_singleton] at h1 ⊢; omega,
    chain_append (by simp) h2 ?_, nodup_append (by simp) h3 ?_⟩
  · rw [List.head?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_hF]; omega),
      head_hF _ _ _ (by omega)]; simp [gadj]; omega
  · intro a ha c hc e; subst e; simp at ha; subst ha
    rw [List.mem_append, mem_hF, mem_vF] at hc; dsimp only at hc; omega

theorem rowx_le (q κ k : ℕ) (hk : k ≤ 4) : F.rowx q κ k ≤ ay q + 3 := by unfold rowx; split_ifs <;> omega

theorem wireOK_corner (q k : ℕ) (hq : q < F.NN) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    wireOK (F.cornerList q k) := by
  have hv := F.rungCh_valid q (k - 1) hq (by omega)
  have hb := F.Xch_bounds _ hv
  have hXc := F.Xc_ge (F.chC (F.rungCh q (k - 1)))
  have hyE := F.yEnd_ge q (F.rungCh q (k - 1)) hq
  have hrow := F.rowx_le q 0 k hk4
  have hXS := XS_eq
  unfold cornerList
  rcases hs : F.lstart q 0 with _ | ι'
  · have hr : F.rowx q 0 k = ay q + 3 - (k - 1) := by simp [rowx, startDown, hs]
    simp only [cornerPre, cornerXs, hs]
    rw [hr] at hrow ⊢
    by_cases h1 : k = 1
    · subst h1; simp only [if_true, true_or]
      exact wireOK_phv _ _ _ _ _ _ _ (by omega) (by omega) (by omega) rfl (by omega)
    by_cases h4 : k = 4
    · subst h4; simp only [if_true, or_true, show (4:ℕ) ≠ 1 by omega, if_false]
      exact wireOK_phv _ _ _ _ _ _ _ (by omega) (by omega) (by omega) rfl (by omega)
    simp only [h1, h4, if_false, or_self, List.nil_append]
    exact wireOK_hv _ _ _ _ _ _ (by omega) (by omega) (by omega) rfl
  · have hl : F.lastX q F.II = some ι' := by simpa [lstart, kappaIdx] using hs
    rw [lastX_spec] at hl
    have h8 := F.Xch_lt ι' _ (F.crosses_valid q ι' hl.2.1) hv
      (F.crosses_lt_rung q ι' (k - 1) hq (by omega) hl.2.1)
    simp only [cornerPre, cornerXs, hs, List.nil_append]
    exact wireOK_hv _ _ _ _ _ _ (by omega) (by omega) (by omega) rfl


theorem wireOK_vh (x y0 n x' y' m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (h3 : 3 ≤ n + m) (hx : x' = x + 1)
    (hy : y' + 1 = y0 + n) : wireOK (vF x y0 n ++ hF x' y' m) := by
  subst hx
  refine ⟨by simp only [List.length_append, length_hF, length_vF]; omega,
    chain_append (chain_vF _ _ _) (chain_hF _ _ _) ?_, nodup_append (nodup_vF _ _ _) (nodup_hF _ _ _) ?_⟩
  · rw [last_vF _ _ _ (by omega), head_hF _ _ _ (by omega)]; simp [gadj]; omega
  · intro a ha b hb e; subst e; rw [mem_vF] at ha; rw [mem_hF] at hb; omega

theorem wireOK_vhB (x y0 n x' y' m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (h3 : 3 ≤ n + m) (hx : x' + 1 = x)
    (hmx : m ≤ x' + 1) (hy : y' + 1 = y0 + n) : wireOK (vF x y0 n ++ hB x' y' m) := by
  subst hx
  refine ⟨by simp only [List.length_append, length_hB, length_vF]; omega,
    chain_append (chain_vF _ _ _) (chain_hB _ _ _ hmx) ?_,
    nodup_append (nodup_vF _ _ _) (nodup_hB _ _ _ hmx) ?_⟩
  · rw [last_vF _ _ _ (by omega), head_hB _ _ _ (by omega)]; simp [gadj]; omega
  · intro a ha b hb e; subst e; rw [mem_vF] at ha; rw [mem_hB _ _ _ hmx] at hb; omega

theorem wireOK_fun (q k : ℕ) (hq : q < F.NN) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    wireOK (F.funList q k) := by
  have hc := F.rungCh_chC q (k - 1) hq (by omega)
  have hp := F.rungCh_chP q (k - 1) hq (by omega)
  have hlt := rpos_lt _ _ (k - 1) (F.rank_lt_DD q hq) (by omega)
  have hD := F.DD_le (F.col q)
  have hZ : F.Zb = F.Yb + 2 * F.NN := rfl
  unfold funList; dsimp only
  have hX : F.Xch (F.rungCh q (k - 1)) = F.Xc (F.col q) + 8 * F.chP (F.rungCh q (k - 1)) + 4 := by
    unfold Xch; rw [hc]
  have hL : F.Lc (F.col q) = F.Xc (F.col q) + 16 * F.DD (F.col q) := rfl
  rw [← hp] at hlt
  split_ifs with h
  · exact wireOK_vh _ _ _ _ _ _ (by omega) (by omega) (by omega) rfl (by omega)
  · exact wireOK_vhB _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem wireOK_Lfin (q x : ℕ) (hq : q < F.NN) (hx : x < 8) : wireOK (F.wlist (5, q, 0, x)) := by
  simp only [wlist, if_true]
  split_ifs
  · exact wireOK_reverse (F.wireOK_corner q _ hq (by omega) (by omega))
  · exact F.wireOK_corner q _ hq (by omega) (by omega)
  · exact wireOK_reverse (F.wireOK_fun q _ hq (by omega) (by omega))
  · exact F.wireOK_fun q _ hq (by omega) (by omega)

end PCNF
end PlanarHC

-- ===== LayoutArc =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
namespace PCNF
open Runs
variable (F : PCNF)

/-- the arc `u → v` is drawn as a unit grid edge from the last point of `u` to the first of `v` -/
def arcOK (u v : Code) : Prop :=
  ∀ a ∈ (F.wlist u).getLast?, ∀ b ∈ (F.wlist v).head?, gadj a b

theorem arcOK_of {u v : Code} {a b : ℕ × ℕ} (hu : (F.wlist u).getLast? = some a)
    (hv : (F.wlist v).head? = some b) (h : gadj a b) : F.arcOK u v := by
  intro a' ha b' hb; rw [hu] at ha; rw [hv] at hb
  simp only [Option.mem_def, Option.some.injEq] at ha hb; subst ha hb; exact h

theorem gadj_h (x y x' y' : ℕ) (h : x + 1 = x' ∨ x' + 1 = x) (hy : y = y') : gadj (x, y) (x', y') := by
  unfold gadj; simp only; omega
theorem gadj_v (x y x' y' : ℕ) (h : y + 1 = y' ∨ y' + 1 = y) (hx : x = x') : gadj (x, y) (x', y') := by
  unfold gadj; simp only; omega

/-! ### endpoints of base wires -/

theorem vc_fst (t : ℕ) (ht : t ≤ 2 * F.n) : (F.wlist (0, t, 0, 0)).head? = some (F.vcIn t, F.Zb + 1) := by
  have := F.vc_gap t ht
  simp only [wlist]; rw [head_hB _ _ _ (by omega)]
theorem vc_lst (t : ℕ) (ht : t ≤ 2 * F.n) : (F.wlist (0, t, 0, 0)).getLast? = some (F.vcOut t, F.Zb + 1) := by
  have := F.vc_gap t ht
  simp only [wlist]; rw [last_hB _ _ _ (by omega)]; congr 2; omega

def yin (p : ℕ) : ℕ := if 1 ≤ p then ay (F.NN - p) + 1 else F.Zb + 1

theorem sv_fst (p : ℕ) (hp : p < F.NN) : (F.wlist (1, p, 0, 0)).head? = some (XS, F.yin p) := by
  simp only [wlist, if_pos hp]; rw [head_vB _ _ _ (by omega)]; rfl
theorem sv_lst (p : ℕ) (hp : p < F.NN) :
    (F.wlist (1, p, 0, 0)).getLast? = some (XS, ay (F.NN - 1 - p) + 2) := by
  have hZ : F.Zb = 3 + 6 * F.NN + 2 * F.NN := rfl
  have hy : ay (F.NN - 1 - p) + 2 + 3 < F.yin p + 1 := by
    unfold yin; split_ifs <;> simp only [ay_eq] <;> omega
  simp only [wlist, if_pos hp]; rw [last_vB _ _ _ (by omega)]; unfold yin at hy; congr 2; omega
theorem svN_fst : (F.wlist (1, F.NN, 0, 0)).head? = some (XS, ay 0 + 1) := by
  simp only [wlist, lt_irrefl, if_false]
  rw [List.append_assoc, List.head?_append, head_vB _ _ _ (by simp [ay_eq, YTop])]; rfl
theorem svN_lst : (F.wlist (1, F.NN, 0, 0)).getLast? = some (F.XR, F.Zb + 1) := by
  have hZ : F.Zb = 3 + 6 * F.NN + 2 * F.NN := rfl
  simp only [wlist, lt_irrefl, if_false]
  rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_vF]; simp [YTop]; omega),
    last_vF _ _ _ (by simp [YTop]; omega)]
  congr 2; simp [YTop]; omega

theorem dv_fst (j k : ℕ) : (F.wlist (2, j, k, 0)).head? =
    some (XS - 1, ay (F.NN - 1 - (j * F.M + k)) + 2) := by
  simp only [wlist]; split_ifs <;> rfl
theorem dv_lst_pos (j k : ℕ) (hj : j < F.J) (hk : k < F.M) (hk1 : 1 ≤ k) :
    (F.wlist (2, j, k, 0)).getLast? = some (XS - 2, ay (F.NN - 1 - (j * F.M + k) + 1) - 1) := by
  have hs := F.slot_lt j k hj hk
  simp only [wlist, if_pos hk1]
  rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_vF]; simp only [ay_eq]; omega),
    last_vF _ _ _ (by simp only [ay_eq]; omega)]
  congr 2; simp only [ay_eq]; omega
theorem dv_lst_zero (j : ℕ) (hj : j < F.J) (hM : 0 < F.M) :
    (F.wlist (2, j, 0, 0)).getLast? = some (XS - 3, ay (F.NN - 1 - (j * F.M + F.M - 1))) := by
  have hs := F.slot_lt j 0 hj hM
  have hs2 := F.slot_lt j (F.M - 1) hj (by omega)
  simp only [wlist, show ¬ (1 ≤ 0) by omega, if_false]
  have hq : F.NN - 1 - (j * F.M + F.M - 1) ≤ F.NN - 1 - (j * F.M + 0) := by omega
  rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_vB]; omega),
    last_vB _ _ _ (by omega)]
  congr 2; simp only [ay_eq] at *; omega

theorem ev_fst (j k : ℕ) : (F.wlist (3, j, k, 0)).head? = some (XS - 2, ay (F.NN - 1 - (j * F.M + k))) := by
  simp only [wlist]; rfl
theorem ev_lst (j k : ℕ) : (F.wlist (3, j, k, 0)).getLast? =
    some (XS - 1, ay (F.NN - 1 - (j * F.M + k)) + 1) := by
  simp only [wlist]; rfl


/-! ### base arcs -/

theorem arc_oval (i o : ℕ) (hi : i < F.n) (ho : o < 2) :
    F.arcOK (F.tlU (0, i, o, 0)) (F.hdU (0, i, o, 0)) := by
  simp only [tlU, hdU, tl0, hd0, vVC]
  refine F.arcOK_of (F.vc_lst _ (by omega)) (F.vc_fst _ (by omega)) ?_
  unfold vcOut vcIn
  rw [if_neg (by omega), if_neg (by omega), show 2 * i + o + 1 - 1 = 2 * i + o by omega]
  exact gadj_h _ _ _ _ (by omega) rfl

theorem Zb_eq : F.Zb = 3 + 6 * F.NN + 2 * F.NN := rfl

theorem arc_conn (a : ℕ) (ha : a < 2) : F.arcOK (F.tlU (1, a, 0, 0)) (F.hdU (1, a, 0, 0)) := by
  have hXS := XS_eq
  simp only [tlU, hdU, tl0, hd0, vVC, vSV]
  by_cases h0 : a = 0
  · subst h0; simp only [if_true]
    have hv : F.vcOut (2 * F.n) = XS + 1 := by unfold vcOut; rw [if_pos rfl]
    rcases Nat.eq_zero_or_pos F.NN with hN | hN
    · have := F.svN_fst; simp only [hN] at this
      refine F.arcOK_of (F.vc_lst _ le_rfl) this (gadj_h _ _ _ _ (by omega) ?_)
      rw [Zb_eq, hN]; rfl
    · refine F.arcOK_of (F.vc_lst _ le_rfl) (F.sv_fst 0 hN) (gadj_h _ _ _ _ (by omega) ?_)
      simp [yin]
  · rw [if_neg h0, if_neg h0]
    refine F.arcOK_of F.svN_lst (F.vc_fst 0 (by omega)) ?_
    unfold vcIn; rw [if_pos rfl]
    have : 12 ≤ F.XR := by unfold XR; have := F.Xc_ge F.CC; omega
    exact gadj_h _ _ _ _ (by omega) rfl

/-- the head of the slot vertex `p + 1` sits right below the tail of slot `p` -/
theorem svS_fst (p : ℕ) (hp : p < F.NN) :
    (F.wlist (1, p + 1, 0, 0)).head? = some (XS, ay (F.NN - 1 - p) + 1) := by
  by_cases h : p + 1 < F.NN
  · rw [F.sv_fst _ h]; unfold yin; rw [if_pos (by omega), show F.NN - (p + 1) = F.NN - 1 - p by omega]
  · rw [show p + 1 = F.NN by omega, F.svN_fst, show F.NN - 1 - p = 0 by omega]

theorem arc_slot (j k x : ℕ) (hj : j < F.J) (hk : k < F.M) (hx1 : 1 ≤ x) (hx : x < 4) :
    F.arcOK (F.tlU (2, j, k, x)) (F.hdU (2, j, k, x)) := by
  have hXS := XS_eq
  have hs := F.slot_lt j k hj hk
  simp only [tlU, hdU, tl0, hd0, vSV, vDV, vEV]
  interval_cases x
  · simp only [show (1:ℕ) ≠ 3 by omega, show (1:ℕ) ≠ 2 by omega, if_false]
    refine F.arcOK_of (F.sv_lst _ hs) (F.svS_fst _ hs) (gadj_v _ _ _ _ (by omega) rfl)
  · simp only [show (2:ℕ) ≠ 3 by omega, if_false, if_true]
    refine F.arcOK_of (F.sv_lst _ hs) (F.dv_fst _ _) (gadj_h _ _ _ _ (by omega) rfl)
  · simp only [if_true, show (3:ℕ) ≠ 2 by omega, if_false]
    refine F.arcOK_of (F.ev_lst _ _) (F.svS_fst _ hs) (gadj_h _ _ _ _ (by omega) rfl)

theorem arc_loop (j k x : ℕ) (hj : j < F.J) (hk : k < F.M) (hx : x < 2) :
    F.arcOK (F.tlU (3, j, k, x)) (F.hdU (3, j, k, x)) := by
  have hXS := XS_eq
  have hs := F.slot_lt j k hj hk
  simp only [tlU, hdU, tl0, hd0, vDV, vEV]
  interval_cases x
  · simp only [if_true]
    exact F.arcOK_of (F.ev_lst _ _) (F.dv_fst _ _) (gadj_v _ _ _ _ (by omega) rfl)
  · simp only [show (1:ℕ) ≠ 0 by omega, if_false]
    by_cases hk1 : k + 1 < F.M
    · rw [Nat.mod_eq_of_lt hk1]
      have hs1 := F.slot_lt j (k + 1) hj hk1
      refine F.arcOK_of (F.dv_lst_pos _ _ hj hk1 (by omega)) (F.ev_fst _ _) (gadj_v _ _ _ _ ?_ rfl)
      simp only [ay_eq]; omega
    · rw [show k + 1 = F.M by omega, Nat.mod_self]
      refine F.arcOK_of (F.dv_lst_zero _ hj (by omega)) (F.ev_fst _ _) (gadj_h _ _ _ _ (by omega) ?_)
      congr 2; omega


/-! ### primary ladders -/

def PL (i : ℕ) : ℕ := F.Lc (2 * (F.n - 1 - i) + 1)
def PLp (i : ℕ) : ℕ := F.Lc (2 * (F.n - 1 - i))

def Pf (i x : ℕ) : ℕ × ℕ :=
  let L := F.PL i; let Lp := F.PLp i; let z := F.Zb
  match x with
  | 0 => (L + 1, z + 2) | 1 => (L, z + 4) | 2 => (L, z + 3) | 3 => (L - 2, z + 2)
  | 4 => (Lp + 1, z + 5) | 5 => (Lp, z + 3) | 6 => (Lp + 3, z + 3) | _ => (Lp + 1, z + 2)
def Pl (i x : ℕ) : ℕ × ℕ :=
  let L := F.PL i; let Lp := F.PLp i; let z := F.Zb
  match x with
  | 0 => (Lp + 2, z + 5) | 1 => (L + 1, z + 3) | 2 => (Lp + 4, z + 3) | 3 => (L, z + 2)
  | 4 => (Lp, z + 2) | 5 => (L - 1, z + 4) | 6 => (Lp + 1, z + 3) | _ => (L - 3, z + 2)

theorem PL_gap (i : ℕ) : F.PLp i + 8 ≤ F.PL i ∧ 10 ≤ F.PLp i := by
  have := F.Lc_gap (2 * (F.n - 1 - i)); have := F.Lc_ge (2 * (F.n - 1 - i))
  unfold PL PLp; omega

theorem P_fst (i x : ℕ) (hx : x < 8) : (F.wlist (4, i, 0, x)).head? = some (F.Pf i x) := by
  have hg := F.PL_gap i
  simp only [wlist]
  rw [show F.Lc (2 * (F.n - 1 - i) + 1) = F.PL i from rfl, show F.Lc (2 * (F.n - 1 - i)) = F.PLp i from rfl]
  interval_cases x <;> simp only [Pf, ↓reduceIte, Nat.reduceEqDiff] <;>
    first
    | rfl
    | (rw [head_hB _ _ _ (by omega)])
    | (rw [head_hF _ _ _ (by omega)])
    | (rw [List.append_assoc, List.head?_append, head_hB _ _ _ (by omega)]; rfl)

theorem P_lst (i x : ℕ) (hx : x < 8) : (F.wlist (4, i, 0, x)).getLast? = some (F.Pl i x) := by
  have hg := F.PL_gap i
  simp only [wlist]
  rw [show F.Lc (2 * (F.n - 1 - i) + 1) = F.PL i from rfl, show F.Lc (2 * (F.n - 1 - i)) = F.PLp i from rfl]
  interval_cases x <;> simp only [Pl, ↓reduceIte, Nat.reduceEqDiff]
  · rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_hB]; omega),
      last_hB _ _ _ (by omega)]; congr 2; omega
  · rfl
  · rw [last_hB _ _ _ (by omega)]; congr 2; omega
  · rw [last_hF _ _ _ (by omega)]; congr 2; omega
  · rfl
  · rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_hF]; omega),
      last_hF _ _ _ (by omega)]; congr 2; omega
  · rw [last_hB _ _ _ (by omega)]; congr 2
  · rw [last_hF _ _ _ (by omega)]; congr 2; omega


theorem vc_lst_even (i : ℕ) (hi : i < F.n) : (F.wlist (0, 2 * i, 0, 0)).getLast? = some (F.PL i + 1, F.Zb + 1) := by
  rw [F.vc_lst _ (by omega)]; unfold vcOut; rw [if_neg (by omega)]
  simp [PL, portCol, Nat.mul_mod_right, Nat.mul_div_cancel_left]
theorem vc_fst_odd (i : ℕ) (hi : i < F.n) : (F.wlist (0, 2 * i + 1, 0, 0)).head? = some (F.PL i, F.Zb + 1) := by
  rw [F.vc_fst _ (by omega)]; unfold vcIn; rw [if_neg (by omega)]
  simp [PL, portCol, Nat.mul_mod_right, Nat.mul_div_cancel_left]
theorem vc_lst_odd (i : ℕ) (hi : i < F.n) : (F.wlist (0, 2 * i + 1, 0, 0)).getLast? = some (F.PLp i + 1, F.Zb + 1) := by
  rw [F.vc_lst _ (by omega)]; unfold vcOut; rw [if_neg (by omega)]
  have h1 : (2 * i + 1) / 2 = i := by omega
  have h2 : (2 * i + 1) % 2 = 1 := by omega
  rw [h1, h2]; simp [PLp, portCol]
theorem vc_fst_even2 (i : ℕ) (hi : i < F.n) : (F.wlist (0, 2 * i + 2, 0, 0)).head? = some (F.PLp i, F.Zb + 1) := by
  rw [F.vc_fst _ (by omega)]; unfold vcIn; rw [if_neg (by omega)]
  have h1 : (2 * i + 2 - 1) / 2 = i := by omega
  have h2 : (2 * i + 2 - 1) % 2 = 1 := by omega
  rw [h1, h2]; simp [PLp, portCol]

theorem tlN_0 : ladTlN 0 = none := rfl
theorem hdN_0 : ladHdN 0 = some 0 := rfl
theorem tlN_1 : ladTlN 1 = some 3 := rfl
theorem hdN_1 : ladHdN 1 = none := rfl
theorem tlN_2 : ladTlN 2 = none := rfl
theorem hdN_2 : ladHdN 2 = some 7 := rfl
theorem tlN_3 : ladTlN 3 = some 4 := rfl
theorem hdN_3 : ladHdN 3 = none := rfl
theorem tlN_4 : ladTlN 4 = some 1 := rfl
theorem hdN_4 : ladHdN 4 = some 0 := rfl
theorem tlN_5 : ladTlN 5 = some 1 := rfl
theorem hdN_5 : ladHdN 5 = some 2 := rfl
theorem tlN_6 : ladTlN 6 = some 3 := rfl
theorem hdN_6 : ladHdN 6 = some 2 := rfl
theorem tlN_7 : ladTlN 7 = some 4 := rfl
theorem hdN_7 : ladHdN 7 = some 5 := rfl
theorem tlN_8 : ladTlN 8 = some 6 := rfl
theorem hdN_8 : ladHdN 8 = some 5 := rfl
theorem tlN_9 : ladTlN 9 = some 6 := rfl
theorem hdN_9 : ladHdN 9 = some 7 := rfl
theorem tlN_10 : ladTlN 10 = some 0 := rfl
theorem hdN_10 : ladHdN 10 = some 4 := rfl
theorem tlN_11 : ladTlN 11 = some 5 := rfl
theorem hdN_11 : ladHdN 11 = some 1 := rfl
theorem tlN_12 : ladTlN 12 = some 2 := rfl
theorem hdN_12 : ladHdN 12 = some 6 := rfl
theorem tlN_13 : ladTlN 13 = some 7 := rfl
theorem hdN_13 : ladHdN 13 = some 3 := rfl

theorem arc_P (i x : ℕ) (hi : i < F.n) (hx : x < 14) :
    F.arcOK (F.tlU (4, i, 0, x)) (F.hdU (4, i, 0, x)) := by
  have hg := F.PL_gap i
  simp only [tlU, hdU, tl0, hd0, vP, vVC]
  interval_cases x
  all_goals simp only [tlN_0, hdN_0, tlN_1, hdN_1, tlN_2, hdN_2, tlN_3, hdN_3, tlN_4, hdN_4, tlN_5, hdN_5, tlN_6, hdN_6, tlN_7, hdN_7, tlN_8, hdN_8, tlN_9, hdN_9, tlN_10, hdN_10, tlN_11, hdN_11, tlN_12, hdN_12, tlN_13, hdN_13, if_true, ↓reduceIte, Nat.reduceEqDiff]
  · exact F.arcOK_of (F.vc_lst_even i hi) (F.P_fst i 0 (by omega)) (gadj_v _ _ _ _ (by omega) rfl)
  · exact F.arcOK_of (F.P_lst i 3 (by omega)) (F.vc_fst_odd i hi) (gadj_v _ _ _ _ (by omega) rfl)
  · exact F.arcOK_of (F.vc_lst_odd i hi) (F.P_fst i 7 (by omega)) (gadj_v _ _ _ _ (by omega) rfl)
  · exact F.arcOK_of (F.P_lst i 4 (by omega)) (F.vc_fst_even2 i hi) (gadj_v _ _ _ _ (by omega) rfl)
  all_goals refine F.arcOK_of (F.P_lst i _ (by omega)) (F.P_fst i _ (by omega)) ?_
  all_goals simp only [Pf, Pl]
  all_goals first
    | exact gadj_h _ _ _ _ (by omega) rfl
    | exact gadj_v _ _ _ _ (by omega) rfl


/-! ### relays, corners, funnels -/

theorem yEnd_next (q ι q2 : ℕ) (hlt : q < q2) (hc : F.crossesB q2 ι = true)
    (hnone : ∀ x, q < x → x < q2 → F.crossesB x ι = false) : F.yEnd q ι = ay q2 := by
  unfold yEnd nextC
  rw [(minIn_spec _ _ _ _).2 ⟨by omega, (F.crosses_lt _ _ hc).1, hc, fun x h1 h2 => hnone x (by omega) h2⟩]

theorem yEnd_last (q ι : ℕ) (hnone : ∀ x, q < x → F.crossesB x ι = false) : F.yEnd q ι = F.Yb - 1 := by
  unfold yEnd nextC
  rw [(minIn_none _ _ _).2 (fun x h1 _ => hnone x (by omega))]

theorem R_fst_down (q ι : ℕ) (hd : F.down ι = true) :
    (F.wlist (6, q, ι, 0)).head? = some (F.Xch ι, ay q + 3) := by
  simp only [wlist, hd, if_true]; rw [head_vF _ _ _ (by omega)]
theorem R_lst_down (q ι : ℕ) (hc : F.crossesB q ι = true) (hd : F.down ι = true) :
    (F.wlist (6, q, ι, 0)).getLast? = some (F.Xch ι, F.yEnd q ι) := by
  have := F.yEnd_ge q ι (F.crosses_lt q ι hc).1
  simp only [wlist, hd, if_true]; rw [last_vF _ _ _ (by omega)]; congr 2; omega
theorem R_fst_up (q ι : ℕ) (hd : F.down ι = false) :
    (F.wlist (6, q, ι, 0)).head? = some (F.Xch ι, F.yEnd q ι) := by
  simp only [wlist, hd, Bool.false_eq_true, if_false]; rw [head_vB _ _ _ (by omega)]
theorem R_lst_up (q ι : ℕ) (hc : F.crossesB q ι = true) (hd : F.down ι = false) :
    (F.wlist (6, q, ι, 0)).getLast? = some (F.Xch ι, ay q + 3) := by
  have := F.yEnd_ge q ι (F.crosses_lt q ι hc).1
  simp only [wlist, hd, Bool.false_eq_true, if_false]; rw [last_vB _ _ _ (by omega)]; congr 2; omega

def cornerHead (q k : ℕ) : ℕ × ℕ :=
  match F.lstart q 0 with
  | some ι' => (F.Xch ι' + 1, F.rowx q 0 k)
  | none => if k = 1 then (XS + 1, ay q + 2) else if k = 4 then (XS + 1, ay q + 1) else (XS + 2, F.rowx q 0 k)

theorem corner_lst (q k : ℕ) (hq : q < F.NN) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (F.cornerList q k).getLast? = some (F.Xch (F.rungCh q (k - 1)), F.yEnd q (F.rungCh q (k - 1))) := by
  have hyE := F.yEnd_ge q (F.rungCh q (k - 1)) hq
  have hrow := F.rowx_le q 0 k hk4
  unfold cornerList
  rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_vF]; omega),
    last_vF _ _ _ (by omega)]
  congr 2; omega

theorem corner_fst (q k : ℕ) (hq : q < F.NN) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (F.cornerList q k).head? = some (F.cornerHead q k) := by
  obtain ⟨h1, -, -⟩ := F.wireOK_corner q k hq hk1 hk4
  have hne : F.cornerPre q k ++ hF (F.cornerXs q k) (F.rowx q 0 k)
      (F.Xch (F.rungCh q (k - 1)) - F.cornerXs q k + 1) ≠ [] := by
    rw [← List.length_pos_iff, List.length_append, length_hF]; omega
  unfold cornerList cornerHead
  rw [List.head?_append_of_ne_nil _ hne]
  rcases hs : F.lstart q 0 with _ | ι'
  · simp only [cornerPre, cornerXs, hs]
    by_cases hk : k = 1
    · subst hk; rfl
    by_cases hk' : k = 4
    · subst hk'; rfl
    simp only [hk, hk', if_false, or_self, List.nil_append]; rw [head_hF _ _ _ (by omega)]
  · simp only [cornerPre, cornerXs, hs, List.nil_append]; rw [head_hF _ _ _ (by omega)]

def funEnd (q k : ℕ) : ℕ × ℕ :=
  let pos := F.chP (F.rungCh q (k - 1)); let D := F.DD (F.col q)
  if pos < 2 * D then (F.Lc (F.col q), F.Zb - pos) else (F.Lc (F.col q) + 1, F.Zb - (4 * D - 1 - pos))

theorem fun_fst (q k : ℕ) (hq : q < F.NN) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (F.funList q k).head? = some (F.Xch (F.rungCh q (k - 1)), F.Yb) := by
  unfold funList; dsimp only
  split_ifs <;> rw [List.head?_append, head_vF _ _ _ (by omega)] <;> rfl

theorem fun_lst (q k : ℕ) (hq : q < F.NN) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    (F.funList q k).getLast? = some (F.funEnd q k) := by
  have hc := F.rungCh_chC q (k - 1) hq (by omega)
  have hp := F.rungCh_chP q (k - 1) hq (by omega)
  have hlt := rpos_lt _ _ (k - 1) (F.rank_lt_DD q hq) (by omega)
  have hX : F.Xch (F.rungCh q (k - 1)) = F.Xc (F.col q) + 8 * F.chP (F.rungCh q (k - 1)) + 4 := by
    unfold Xch; rw [hc]
  have hL : F.Lc (F.col q) = F.Xc (F.col q) + 16 * F.DD (F.col q) := rfl
  rw [← hp] at hlt
  unfold funList funEnd; dsimp only
  split_ifs with h
  · rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_hF]; omega),
      last_hF _ _ _ (by omega)]; congr 2; omega
  · rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_hB]; omega),
      last_hB _ _ _ (by omega)]; congr 2; omega


def cEnd (q k : ℕ) : ℕ × ℕ := (F.Xch (F.rungCh q (k - 1)), F.yEnd q (F.rungCh q (k - 1)))
def fTop (q k : ℕ) : ℕ × ℕ := (F.Xch (F.rungCh q (k - 1)), F.Yb)

def finF (q x : ℕ) : ℕ × ℕ :=
  match x with
  | 0 => F.cornerHead q 1 | 1 => F.cEnd q 2 | 2 => F.cornerHead q 3 | 3 => F.cEnd q 4
  | 4 => F.fTop q 1 | 5 => F.funEnd q 2 | 6 => F.fTop q 3 | _ => F.funEnd q 4
def finL (q x : ℕ) : ℕ × ℕ :=
  match x with
  | 0 => F.cEnd q 1 | 1 => F.cornerHead q 2 | 2 => F.cEnd q 3 | 3 => F.cornerHead q 4
  | 4 => F.funEnd q 1 | 5 => F.fTop q 2 | 6 => F.funEnd q 3 | _ => F.fTop q 4

theorem fin_fst (q x : ℕ) (hq : q < F.NN) (hx : x < 8) : (F.wlist (5, q, 0, x)).head? = some (F.finF q x) := by
  simp only [wlist, if_true]
  interval_cases x <;> simp only [finF, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd,
    Nat.lt_irrefl, true_or, or_true, or_false, false_or, List.head?_reverse, show ¬ (4 < 4) by omega,
    show ¬ (5 < 4) by omega, show ¬ (6 < 4) by omega, show ¬ (7 < 4) by omega,
    show (0 < 4) by omega, show (1 < 4) by omega, show (2 < 4) by omega, show (3 < 4) by omega]
  · exact F.corner_fst q 1 hq le_rfl (by omega)
  · exact F.corner_lst q 2 hq (by omega) (by omega)
  · exact F.corner_fst q 3 hq (by omega) (by omega)
  · exact F.corner_lst q 4 hq (by omega) (by omega)
  · exact F.fun_fst q 1 hq le_rfl (by omega)
  · exact F.fun_lst q 2 hq (by omega) (by omega)
  · exact F.fun_fst q 3 hq (by omega) (by omega)
  · exact F.fun_lst q 4 hq (by omega) (by omega)

theorem fin_lst (q x : ℕ) (hq : q < F.NN) (hx : x < 8) : (F.wlist (5, q, 0, x)).getLast? = some (F.finL q x) := by
  simp only [wlist, if_true]
  interval_cases x <;> simp only [finL, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceAdd,
    Nat.lt_irrefl, true_or, or_true, or_false, false_or, List.getLast?_reverse, show ¬ (4 < 4) by omega,
    show ¬ (5 < 4) by omega, show ¬ (6 < 4) by omega, show ¬ (7 < 4) by omega,
    show (0 < 4) by omega, show (1 < 4) by omega, show (2 < 4) by omega, show (3 < 4) by omega]
  · exact F.corner_lst q 1 hq le_rfl (by omega)
  · exact F.corner_fst q 2 hq (by omega) (by omega)
  · exact F.corner_lst q 3 hq (by omega) (by omega)
  · exact F.corner_fst q 4 hq (by omega) (by omega)
  · exact F.fun_lst q 1 hq le_rfl (by omega)
  · exact F.fun_fst q 2 hq (by omega) (by omega)
  · exact F.fun_lst q 3 hq (by omega) (by omega)
  · exact F.fun_fst q 4 hq (by omega) (by omega)


theorem cornerHead_gadj (q k k' : ℕ) (hk : 1 ≤ k ∧ k ≤ 4) (hk' : 1 ≤ k' ∧ k' ≤ 4)
    (h : (k = 2 ∧ k' = 1) ∨ (k = 2 ∧ k' = 3) ∨ (k = 4 ∧ k' = 3)) :
    gadj (F.cornerHead q k) (F.cornerHead q k') := by
  have hXS := XS_eq
  unfold cornerHead
  rcases hs : F.lstart q 0 with _ | ι'
  · simp only [rowx, startDown, hs]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [gadj] <;> omega
  · simp only [rowx, startDown, hs]
    apply gadj_v _ _ _ _ _ rfl
    split_ifs <;> omega

theorem funEnd_eq (q k : ℕ) (hq : q < F.NN) (hk : 1 ≤ k ∧ k ≤ 4) :
    F.funEnd q k = (if k ≤ 2 then F.Lc (F.col q) else F.Lc (F.col q) + 1,
      F.Zb - (2 * F.cnt (F.col q) q + (if k = 2 ∨ k = 3 then 1 else 0))) := by
  have ht := F.rank_lt_DD q hq
  unfold funEnd; dsimp only
  rw [F.rungCh_chP q (k - 1) hq (by omega)]
  unfold rpos
  rcases hk with ⟨h1, h4⟩
  interval_cases k <;> simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceSub, Nat.reduceMod,
    or_false, false_or, or_true, true_or, Nat.add_zero, Nat.reduceLeDiff] <;>
    (try split_ifs) <;> first
    | rfl
    | (exfalso; omega)
    | (simp only [Prod.mk.injEq]; omega)
    | (congr 2; omega)

theorem funEnd_k (q : ℕ) (hq : q < F.NN) :
    F.funEnd q 1 = (F.Lc (F.col q), F.Zb - 2 * F.cnt (F.col q) q) ∧
    F.funEnd q 2 = (F.Lc (F.col q), F.Zb - (2 * F.cnt (F.col q) q + 1)) ∧
    F.funEnd q 3 = (F.Lc (F.col q) + 1, F.Zb - (2 * F.cnt (F.col q) q + 1)) ∧
    F.funEnd q 4 = (F.Lc (F.col q) + 1, F.Zb - 2 * F.cnt (F.col q) q) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [F.funEnd_eq q _ hq (by omega)] <;> simp

theorem arc_fin_int (q x : ℕ) (hq : q < F.NN) (hx4 : 4 ≤ x) (hx : x < 14)
    (hrung : 10 ≤ x → ∀ q'', F.crossesB q'' (F.rungCh q (x - 10)) = false) :
    F.arcOK (F.tlU (5, q, 0, x)) (F.hdU (5, q, 0, x)) := by
  have hD := F.DD_le (F.col q)
  have ht := F.rank_lt_DD q hq
  have hZ : F.Zb = F.Yb + 2 * F.NN := rfl
  have hYb : 3 ≤ F.Yb := by simp [Yb, ay_eq]
  simp only [tlU, hdU, vL]
  interval_cases x <;> simp only [tlN_0, hdN_0, tlN_1, hdN_1, tlN_2, hdN_2, tlN_3, hdN_3, tlN_4, hdN_4, tlN_5, hdN_5, tlN_6, hdN_6, tlN_7, hdN_7, tlN_8, hdN_8, tlN_9, hdN_9, tlN_10, hdN_10, tlN_11, hdN_11, tlN_12, hdN_12, tlN_13, hdN_13] <;>
    refine F.arcOK_of (F.fin_lst q _ hq (by omega)) (F.fin_fst q _ hq (by omega)) ?_ <;>
    simp only [finF, finL]
  · exact F.cornerHead_gadj q 2 1 (by omega) (by omega) (by omega)
  · exact F.cornerHead_gadj q 2 3 (by omega) (by omega) (by omega)
  · exact F.cornerHead_gadj q 4 3 (by omega) (by omega) (by omega)
  all_goals try (rw [F.funEnd_eq q _ hq (by omega), F.funEnd_eq q _ hq (by omega)]; simp; first
    | exact gadj_v _ _ _ _ (by omega) rfl
    | exact gadj_h _ _ _ _ (by omega) (by omega))
  all_goals simp only [cEnd, fTop, Nat.reduceSub, Nat.reduceAdd]
  all_goals first
    | (rw [F.yEnd_last q _ (fun x _ => hrung (by omega) x)]; exact gadj_v _ _ _ _ (by omega) rfl)
    | (simp only [Nat.reduceSub] at hrung
       rw [F.yEnd_last q _ (fun x _ => hrung (by omega) x)]; exact gadj_v _ _ _ _ (by omega) rfl)


/-! ### segment ladders `(q, ι + 1)` -/

def segF (q ι x : ℕ) : ℕ × ℕ :=
  let Xe := F.Xch ι; let aa := ay q; let r := F.rowx q (ι + 1)
  match F.lstart q (ι + 1) with
  | none => match x with
    | 0 => (XS + 1, aa + 2) | 1 => (XS + 4, aa + 2) | 2 => (XS + 2, aa + 1) | 3 => (XS + 2, aa)
    | 4 => (Xe - 3, r 1) | 5 => (Xe - 1, r 2) | 6 => (Xe - 3, r 3) | _ => (Xe - 1, r 4)
  | some ι' => match x with
    | 0 => (F.Xch ι' + 1, r 1) | 1 => (F.Xch ι' + 3, r 2) | 2 => (F.Xch ι' + 1, r 3) | 3 => (F.Xch ι' + 3, r 4)
    | 4 => (Xe - 3, r 1) | 5 => (Xe - 1, r 2) | 6 => (Xe - 3, r 3) | _ => (Xe - 1, r 4)

def segL (q ι x : ℕ) : ℕ × ℕ :=
  let Xe := F.Xch ι; let aa := ay q; let r := F.rowx q (ι + 1)
  match F.lstart q (ι + 1) with
  | none => match x with
    | 0 => (Xe - 4, aa + 3) | 1 => (XS + 2, aa + 2) | 2 => (Xe - 4, aa + 1) | 3 => (XS + 1, aa + 1)
    | 4 => (Xe - 1, r 1) | 5 => (XS + 5, r 2) | 6 => (Xe - 1, r 3) | _ => (XS + 3, r 4)
  | some ι' => match x with
    | 0 => (Xe - 4, r 1) | 1 => (F.Xch ι' + 1, r 2) | 2 => (Xe - 4, r 3) | 3 => (F.Xch ι' + 1, r 4)
    | 4 => (Xe - 1, r 1) | 5 => (F.Xch ι' + 4, r 2) | 6 => (Xe - 1, r 3) | _ => (F.Xch ι' + 4, r 4)

theorem seg_bounds (q ι : ℕ) (hc : F.crossesB q ι = true) :
    14 ≤ F.Xch ι ∧ ∀ ι', F.lstart q (ι + 1) = some ι' → F.Xch ι' + 8 ≤ F.Xch ι := by
  have hv := F.crosses_valid q ι hc
  have hb := F.Xch_bounds ι hv
  have hXc := F.Xc_ge (F.chC ι)
  refine ⟨by omega, fun ι' hs => ?_⟩
  rw [lstart_seg, lastX_spec] at hs
  exact F.Xch_lt ι' ι (F.crosses_valid q ι' hs.2.1) hv hs.1

theorem seg_ends (q ι x : ℕ) (hc : F.crossesB q ι = true) (hx : x < 8) :
    (F.wlist (5, q, ι + 1, x)).head? = some (F.segF q ι x) ∧
    (F.wlist (5, q, ι + 1, x)).getLast? = some (F.segL q ι x) := by
  obtain ⟨hb1, hb2⟩ := F.seg_bounds q ι hc
  have hXS := XS_eq
  simp only [wlist, show ι + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel]
  unfold segF segL
  rcases hs : F.lstart q (ι + 1) with _ | ι'
  · simp only [Option.isNone_none, if_true]
    interval_cases x <;> simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceAdd, true_or,
      or_true, or_false, false_or, OfNat.ofNat_ne_zero, one_ne_zero]
    all_goals refine ⟨?_, ?_⟩
    all_goals first
      | rfl
      | (rw [head_hF _ _ _ (by omega)])
      | (rw [head_hB _ _ _ (by omega)])
      | (rw [last_hF _ _ _ (by omega)] <;> congr 2 <;> omega)
      | (rw [last_hB _ _ _ (by omega)] <;> congr 2 <;> omega)
      | (rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_hF]; omega),
          last_hF _ _ _ (by omega)] <;> congr 2 <;> omega)
  · have h8 := hb2 ι' hs
    simp only [Option.isNone_some, Bool.false_eq_true, if_false, startX, hs]
    interval_cases x <;> simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceAdd, true_or,
      or_true, or_false, false_or, OfNat.ofNat_ne_zero, one_ne_zero]
    all_goals refine ⟨?_, ?_⟩
    all_goals first
      | rfl
      | (rw [head_hF _ _ _ (by omega)])
      | (rw [head_hB _ _ _ (by omega)])
      | (rw [last_hF _ _ _ (by omega)] <;> congr 2 <;> omega)
      | (rw [last_hB _ _ _ (by omega)] <;> congr 2 <;> omega)
      | (rw [List.getLast?_append_of_ne_nil _ (by rw [← List.length_pos_iff, length_hF]; omega),
          last_hF _ _ _ (by omega)] <;> congr 2 <;> omega)


theorem arc_seg_int (q ι x : ℕ) (hc : F.crossesB q ι = true) (hx4 : 4 ≤ x) (hx : x < 14) :
    F.arcOK (F.tlU (5, q, ι + 1, x)) (F.hdU (5, q, ι + 1, x)) := by
  obtain ⟨hb1, hb2⟩ := F.seg_bounds q ι hc
  have hXS := XS_eq
  simp only [tlU, hdU, vL]
  interval_cases x <;> simp only [tlN_0, hdN_0, tlN_1, hdN_1, tlN_2, hdN_2, tlN_3, hdN_3, tlN_4, hdN_4, tlN_5, hdN_5, tlN_6, hdN_6, tlN_7, hdN_7, tlN_8, hdN_8, tlN_9, hdN_9, tlN_10, hdN_10, tlN_11, hdN_11, tlN_12, hdN_12, tlN_13, hdN_13] <;>
    refine F.arcOK_of (F.seg_ends q ι _ hc (by omega)).2 (F.seg_ends q ι _ hc (by omega)).1 ?_ <;>
    unfold segF segL <;> dsimp only <;> rcases hs : F.lstart q (ι + 1) with _ | ι' <;>
    simp only [rowx, startDown, hs, Bool.false_eq_true, ↓reduceIte]
  all_goals (try have h8 := hb2 _ hs)
  all_goals (try split_ifs)
  all_goals first
    | exact gadj_h _ _ _ _ (by omega) (by omega)
    | exact gadj_v _ _ _ _ (by omega) (by omega)


/-! ### the vertex above a crossing -/

theorem above_end (q ι : ℕ) (hc : F.crossesB q ι = true) :
    (F.down ι = true → (F.wlist (F.above q ι)).getLast? = some (F.Xch ι, ay q)) ∧
    (F.down ι = false → (F.wlist (F.above q ι)).head? = some (F.Xch ι, ay q)) := by
  unfold above
  rcases hp : F.prevC q ι with _ | q''
  · simp only [vL]
    have ho := F.crosses_owner_lt q ι hc
    have hq := (F.crosses_lt q ι hc).1
    have hy : F.yEnd (F.owner ι) ι = ay q :=
      F.yEnd_next _ _ _ ho hc (fun x _ h2 => (F.prevC_none q ι).1 hp x h2)
    have hr := F.rungCh_owner_rng q ι hc
    have hrl := F.rng_lt ι
    have hdi := F.down_iff ι
    constructor
    · intro hd
      rw [F.fin_lst _ _ (by omega) (by omega)]
      have : F.rng ι = 0 ∨ F.rng ι = 2 := by have := hdi.1 hd; omega
      rcases this with h | h <;> rw [h] at hr ⊢ <;> simp only [finL, cEnd, Nat.reduceSub, Nat.reduceAdd] <;>
        rw [hr, hy]
    · intro hd
      rw [F.fin_fst _ _ (by omega) (by omega)]
      have : F.rng ι = 1 ∨ F.rng ι = 3 := by
        have : ¬ (F.rng ι % 2 = 0) := fun h => by rw [← hdi] at h; rw [h] at hd; exact absurd hd (by simp)
        omega
      rcases this with h | h <;> rw [h] at hr ⊢ <;> simp only [finF, cEnd, Nat.reduceSub, Nat.reduceAdd] <;>
        rw [hr, hy]
  · obtain ⟨hlt, hc'', hno⟩ := (F.prevC_spec q ι q'').1 hp
    have hy : F.yEnd q'' ι = ay q := F.yEnd_next _ _ _ hlt hc hno
    simp only [vR]
    exact ⟨fun hd => by rw [F.R_lst_down _ _ hc'' hd, hy], fun hd => by rw [F.R_fst_up _ _ hd, hy]⟩

theorem cnt_lastOcc (c q q'' : ℕ) (h : F.lastOcc c q = some q'') : F.cnt c q = F.cnt c q'' + 1 := by
  obtain ⟨hlt, hcol, hno⟩ := (F.lastOcc_spec c q q'').1 h
  have key : ∀ m, q'' + 1 + m ≤ q → F.cnt c (q'' + 1 + m) = F.cnt c q'' + 1 := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.add_zero, F.cnt_succ, if_pos hcol]
    | succ m ih =>
      intro hm
      rw [← Nat.add_assoc, F.cnt_succ, ih (by omega), if_neg (hno _ (by omega) (by omega))]
  have := key (q - (q'' + 1)) (by omega)
  rwa [show q'' + 1 + (q - (q'' + 1)) = q by omega] at this

theorem cnt_lastOcc_none (c q : ℕ) (h : F.lastOcc c q = none) : F.cnt c q = 0 := by
  have hno := (F.lastOcc_none c q).1 h
  have key : ∀ m, m ≤ q → F.cnt c m = 0 := by
    intro m
    induction m with
    | zero => intro _; simp [cnt]
    | succ m ih => intro hm; rw [F.cnt_succ, ih (by omega), if_neg (hno m (by omega))]
  exact key q le_rfl


/-! ### external ladder arcs -/

theorem slotArc_ends (q : ℕ) :
    F.tl0 (F.slotArc q) = vSV (F.spos q) ∧ F.hd0 (F.slotArc q) = vSV (F.spos q + 1) := by
  have := Nat.div_add_mod' (F.spos q) F.M
  simp only [slotArc, eSlot, tl0, hd0, show (0:ℕ) ≠ 3 by omega, show (0:ℕ) ≠ 2 by omega, if_false]
  rw [this]; simp

theorem sv_spos_lst (q : ℕ) (hq : q < F.NN) :
    (F.wlist (vSV (F.spos q))).getLast? = some (XS, ay q + 2) := by
  rw [vSV, F.sv_lst _ (by unfold spos; omega)]; unfold spos; rw [show F.NN - 1 - (F.NN - 1 - q) = q by omega]
theorem sv_spos_fst (q : ℕ) (hq : q < F.NN) :
    (F.wlist (vSV (F.spos q + 1))).head? = some (XS, ay q + 1) := by
  rw [vSV, F.svS_fst _ (by unfold spos; omega)]; unfold spos; rw [show F.NN - 1 - (F.NN - 1 - q) = q by omega]

theorem eR2_ends (q ι' : ℕ) :
    F.tl0 (eR q ι' 2) = (if F.down ι' then F.above q ι' else vR q ι') ∧
    F.hd0 (eR q ι' 2) = (if F.down ι' then vR q ι' else F.above q ι') := by
  simp only [eR, tl0, hd0, show (2:ℕ) ≠ 1 by omega, show (2:ℕ) ≠ 0 by omega, if_false]; simp

theorem down_of_chP (ι : ℕ) (hv : F.valid ι) (h : F.chP ι % 2 = 0) : F.down ι = true :=
  (F.down_iff_even ι hv).2 h
theorem up_of_chP (ι : ℕ) (hv : F.valid ι) (h : F.chP ι % 2 = 1) : F.down ι = false := by
  rcases hd : F.down ι
  · rfl
  · have := (F.down_iff_even ι hv).1 hd; omega

theorem arc_seg_ext (q ι x : ℕ) (hc : F.crossesB q ι = true) (hx : x < 4) :
    F.arcOK (F.tlU (5, q, ι + 1, x)) (F.hdU (5, q, ι + 1, x)) := by
  obtain ⟨hb1, hb2⟩ := F.seg_bounds q ι hc
  have hXS := XS_eq
  have hq := (F.crosses_lt q ι hc).1
  have hv := F.crosses_valid q ι hc
  have hls := F.lstart_seg q ι
  have hA : F.Aarc q (ι + 1) = F.headAt q ι := by simp [Aarc, kappaIdx]
  have hB : F.Barc q (ι + 1) = eR q ι (if F.down ι then 0 else 1) := by simp [Barc]
  simp only [tlU, hdU, vL]
  interval_cases x <;> simp only [tlN_0, hdN_0, tlN_1, hdN_1, tlN_2, hdN_2, tlN_3, hdN_3, tlN_4, hdN_4, tlN_5, hdN_5, tlN_6, hdN_6, tlN_7, hdN_7, tlN_8, hdN_8, tlN_9, hdN_9, tlN_10, hdN_10, tlN_11, hdN_11, tlN_12, hdN_12, tlN_13, hdN_13, ↓reduceIte, Nat.reduceEqDiff, hA, hB]
  · -- arc 0 : tail of the head arc → x₁
    have e0 := (F.seg_ends q ι 0 hc (by omega)).1
    unfold headAt; unfold segF at e0; rw [hls] at e0
    rcases hl : F.lastX q ι with _ | ι'
    · rw [hl] at e0; rw [(F.slotArc_ends q).1]
      exact F.arcOK_of (F.sv_spos_lst q hq) e0 (gadj_h _ _ _ _ (by omega) rfl)
    · rw [hl] at e0; simp only [rowx, startDown, hls, hl] at e0
      have hc' := ((F.lastX_spec q ι ι').1 hl).2.1
      rw [(F.eR2_ends q ι').1]
      rcases hd : F.down ι'
      · simp only [hd, Bool.false_eq_true, if_false, vR] at e0 ⊢
        exact F.arcOK_of (F.R_lst_up q ι' hc' hd) e0 (gadj_h _ _ _ _ (by omega) rfl)
      · simp only [hd, if_true] at e0 ⊢
        exact F.arcOK_of ((F.above_end q ι' hc').1 hd) e0 (gadj_h _ _ _ _ (by omega) (by omega))
  · -- arc 1 : x₄ → head of the head arc
    have e3 := (F.seg_ends q ι 3 hc (by omega)).2
    unfold headAt; unfold segL at e3; rw [hls] at e3
    rcases hl : F.lastX q ι with _ | ι'
    · rw [hl] at e3; rw [(F.slotArc_ends q).2]
      exact F.arcOK_of e3 (F.sv_spos_fst q hq) (gadj_h _ _ _ _ (by omega) rfl)
    · rw [hl] at e3; simp only [rowx, startDown, hls, hl] at e3
      have hc' := ((F.lastX_spec q ι ι').1 hl).2.1
      rw [(F.eR2_ends q ι').2]
      rcases hd : F.down ι'
      · simp only [hd, Bool.false_eq_true, if_false] at e3 ⊢
        exact F.arcOK_of e3 ((F.above_end q ι' hc').2 hd) (gadj_h _ _ _ _ (by omega) (by omega))
      · simp only [hd, if_true, vR] at e3 ⊢
        exact F.arcOK_of e3 (F.R_fst_down q ι' hd) (gadj_h _ _ _ _ (by omega) (by omega))
  · -- arc 2 : tail of the upper piece → y₄
    have e7 := (F.seg_ends q ι 7 hc (by omega)).1
    unfold segF at e7; rw [hls] at e7
    rcases hl : F.lastX q ι with _ | ι'
    · rw [hl] at e7
      have hd := F.down_of_chP ι hv (by rw [F.cross_first q ι hc hl])
      simp only [rowx, startDown, hls, hl, Bool.false_eq_true, if_false] at e7
      simp only [hd, if_true, eR, tl0, show (0:ℕ) ≠ 1 by omega, if_false]
      exact F.arcOK_of ((F.above_end q ι hc).1 hd) e7 (gadj_h _ _ _ _ (by omega) (by omega))
    · rw [hl] at e7
      have halt := F.cross_alt q ι ι' hc hl
      have hc' := ((F.lastX_spec q ι ι').1 hl).2.1
      have hv' := F.crosses_valid q ι' hc'
      simp only [rowx, startDown, hls, hl] at e7
      rcases hd : F.down ι
      · have hd' : F.down ι' = true := F.down_of_chP ι' hv' (by
          have := (F.down_iff_even ι hv).not.1 (by rw [hd]; simp); omega)
        simp only [hd', if_true] at e7
        simp only [hd, Bool.false_eq_true, if_false, eR, tl0, show (1:ℕ) ≠ 0 by omega, vR]
        exact F.arcOK_of (F.R_lst_up q ι hc hd) e7 (gadj_h _ _ _ _ (by omega) (by omega))
      · have hd' : F.down ι' = false := F.up_of_chP ι' hv' (by
          have := (F.down_iff_even ι hv).1 hd; omega)
        simp only [hd', Bool.false_eq_true, if_false] at e7
        simp only [hd, if_true, eR, tl0, show (0:ℕ) ≠ 1 by omega, if_false]
        exact F.arcOK_of ((F.above_end q ι hc).1 hd) e7 (gadj_h _ _ _ _ (by omega) (by omega))
  · -- arc 3 : y₁ → head of the upper piece
    have e4 := (F.seg_ends q ι 4 hc (by omega)).2
    unfold segL at e4; rw [hls] at e4
    rcases hl : F.lastX q ι with _ | ι'
    · rw [hl] at e4
      have hd := F.down_of_chP ι hv (by rw [F.cross_first q ι hc hl])
      simp only [rowx, startDown, hls, hl, Bool.false_eq_true, if_false] at e4
      simp only [hd, if_true, eR, hd0, show (0:ℕ) ≠ 1 by omega, if_false, vR]
      exact F.arcOK_of e4 (F.R_fst_down q ι hd) (gadj_h _ _ _ _ (by omega) (by omega))
    · rw [hl] at e4
      have halt := F.cross_alt q ι ι' hc hl
      have hc' := ((F.lastX_spec q ι ι').1 hl).2.1
      have hv' := F.crosses_valid q ι' hc'
      simp only [rowx, startDown, hls, hl] at e4
      rcases hd : F.down ι
      · have hd' : F.down ι' = true := F.down_of_chP ι' hv' (by
          have := (F.down_iff_even ι hv).not.1 (by rw [hd]; simp); omega)
        simp only [hd', if_true] at e4
        simp only [hd, Bool.false_eq_true, if_false, eR, hd0, show (1:ℕ) ≠ 0 by omega]
        exact F.arcOK_of e4 ((F.above_end q ι hc).2 hd) (gadj_h _ _ _ _ (by omega) (by omega))
      · have hd' : F.down ι' = false := F.up_of_chP ι' hv' (by
          have := (F.down_iff_even ι hv).1 hd; omega)
        simp only [hd', Bool.false_eq_true, if_false] at e4
        simp only [hd, if_true, eR, hd0, show (0:ℕ) ≠ 1 by omega, if_false, vR]
        exact F.arcOK_of e4 (F.R_fst_down q ι hd) (gadj_h _ _ _ _ (by omega) (by omega))


theorem tgtAt_ends (q : ℕ) :
    (∀ q'', F.lastOcc (F.col q) q = some q'' →
      F.tl0 (F.tgtAt q q) = vL q'' 0 6 ∧ F.hd0 (F.tgtAt q q) = vL q'' 0 5) ∧
    (F.lastOcc (F.col q) q = none →
      F.tl0 (F.tgtAt q q) = vVC (2 * (F.litN q).2 + (if (F.litN q).1 then 0 else 1)) ∧
      F.hd0 (F.tgtAt q q) = vVC (2 * (F.litN q).2 + (if (F.litN q).1 then 0 else 1) + 1)) := by
  refine ⟨fun q'' h => ?_, fun h => ?_⟩
  · simp only [tgtAt, h, eL, tl0, hd0, tlN_8, hdN_8]; constructor <;> first | trivial | rfl
  · simp only [tgtAt, h, portC, eOval, tl0, hd0]; constructor <;> first | trivial | rfl

theorem arc_fin_ext (q x : ℕ) (hq : q < F.NN) (hx : x < 4) :
    F.arcOK (F.tlU (5, q, 0, x)) (F.hdU (5, q, 0, x)) := by
  have hXS := XS_eq
  have hD := F.DD_le (F.col q)
  have ht := F.rank_lt_DD q hq
  have hZ : F.Zb = F.Yb + 2 * F.NN := rfl
  have hYb : 3 ≤ F.Yb := by simp [Yb, ay_eq]
  have hls : F.lstart q 0 = F.lastX q F.II := by simp [lstart, kappaIdx]
  have hA : F.Aarc q 0 = F.headAt q F.II := by simp [Aarc, kappaIdx]
  have hB : F.Barc q 0 = F.tgtAt q q := by simp [Barc]
  simp only [tlU, hdU, vL]
  interval_cases x <;> simp only [tlN_0, hdN_0, tlN_1, hdN_1, tlN_2, hdN_2, tlN_3, hdN_3, tlN_4, hdN_4, tlN_5, hdN_5, tlN_6, hdN_6, tlN_7, hdN_7, tlN_8, hdN_8, tlN_9, hdN_9, tlN_10, hdN_10, tlN_11, hdN_11, tlN_12, hdN_12, tlN_13, hdN_13, ↓reduceIte, Nat.reduceEqDiff, hA, hB]
  · have e0 := F.fin_fst q 0 hq (by omega)
    simp only [finF, cornerHead, hls] at e0
    unfold headAt
    rcases hl : F.lastX q F.II with _ | ι'
    · rw [hl] at e0; simp only [if_true] at e0; rw [(F.slotArc_ends q).1]
      exact F.arcOK_of (F.sv_spos_lst q hq) e0 (gadj_h _ _ _ _ (by omega) rfl)
    · rw [hl] at e0
      have hc' := ((F.lastX_spec q _ ι').1 hl).2.1
      have hd := F.up_of_chP ι' (F.crosses_valid q ι' hc') (F.cross_last q ι' hl)
      simp only [rowx, startDown, hls, hl, hd, Bool.false_eq_true, if_false] at e0
      rw [(F.eR2_ends q ι').1]; simp only [hd, Bool.false_eq_true, if_false, vR]
      exact F.arcOK_of (F.R_lst_up q ι' hc' hd) e0 (gadj_h _ _ _ _ (by omega) (by omega))
  · have e3 := F.fin_lst q 3 hq (by omega)
    simp only [finL, cornerHead, hls] at e3
    unfold headAt
    rcases hl : F.lastX q F.II with _ | ι'
    · rw [hl] at e3; simp only [show (4:ℕ) ≠ 1 by omega, if_true, if_false] at e3
      rw [(F.slotArc_ends q).2]
      exact F.arcOK_of e3 (F.sv_spos_fst q hq) (gadj_h _ _ _ _ (by omega) rfl)
    · rw [hl] at e3
      have hc' := ((F.lastX_spec q _ ι').1 hl).2.1
      have hd := F.up_of_chP ι' (F.crosses_valid q ι' hc') (F.cross_last q ι' hl)
      simp only [rowx, startDown, hls, hl, hd, Bool.false_eq_true, if_false] at e3
      rw [(F.eR2_ends q ι').2]; simp only [hd, Bool.false_eq_true, if_false]
      exact F.arcOK_of e3 ((F.above_end q ι' hc').2 hd) (gadj_h _ _ _ _ (by omega) (by omega))
  · have e7 := F.fin_fst q 7 hq (by omega)
    simp only [finF] at e7; rw [(F.funEnd_k q hq).2.2.2] at e7
    rcases ho : F.lastOcc (F.col q) q with _ | q''
    · rw [((F.tgtAt_ends q).2 ho).1]
      have h0 := F.cnt_lastOcc_none _ _ ho
      have hi := F.litN_lt q hq
      have hpc := F.portCol_litN q
      refine F.arcOK_of (F.vc_lst _ (by split_ifs <;> omega)) e7 ?_
      unfold vcOut; rw [if_neg (by split_ifs <;> omega)]
      have h1 : (2 * (F.litN q).2 + (if (F.litN q).1 then 0 else 1)) / 2 = (F.litN q).2 := by split_ifs <;> omega
      have h2 : (2 * (F.litN q).2 + (if (F.litN q).1 then 0 else 1)) % 2 = (if (F.litN q).1 then 0 else 1) := by
        split_ifs <;> omega
      rw [h1, h2, hpc, h0]
      exact gadj_v _ _ _ _ (by omega) rfl
    · rw [((F.tgtAt_ends q).1 q'' ho).1]
      obtain ⟨hlt, hcol, -⟩ := (F.lastOcc_spec _ _ _).1 ho
      have hcnt := F.cnt_lastOcc _ _ _ ho
      have e6 := F.fin_lst q'' 6 (by omega) (by omega)
      simp only [finL] at e6; rw [(F.funEnd_k q'' (by omega)).2.2.1] at e6
      rw [hcol] at e6
      exact F.arcOK_of e6 e7 (gadj_v _ _ _ _ (by omega) rfl)
  · have e4 := F.fin_lst q 4 hq (by omega)
    simp only [finL] at e4; rw [(F.funEnd_k q hq).1] at e4
    rcases ho : F.lastOcc (F.col q) q with _ | q''
    · rw [((F.tgtAt_ends q).2 ho).2]
      have h0 := F.cnt_lastOcc_none _ _ ho
      have hi := F.litN_lt q hq
      have hpc := F.portCol_litN q
      refine F.arcOK_of e4 (F.vc_fst _ (by split_ifs <;> omega)) ?_
      unfold vcIn; rw [if_neg (by omega), Nat.add_sub_cancel]
      have h1 : (2 * (F.litN q).2 + (if (F.litN q).1 then 0 else 1)) / 2 = (F.litN q).2 := by split_ifs <;> omega
      have h2 : (2 * (F.litN q).2 + (if (F.litN q).1 then 0 else 1)) % 2 = (if (F.litN q).1 then 0 else 1) := by
        split_ifs <;> omega
      rw [h1, h2, hpc, h0]
      exact gadj_v _ _ _ _ (by omega) rfl
    · rw [((F.tgtAt_ends q).1 q'' ho).2]
      obtain ⟨hlt, hcol, -⟩ := (F.lastOcc_spec _ _ _).1 ho
      have hcnt := F.cnt_lastOcc _ _ _ ho
      have e5 := F.fin_fst q'' 5 (by omega) (by omega)
      simp only [finF] at e5; rw [(F.funEnd_k q'' (by omega)).2.1] at e5
      rw [hcol] at e5
      exact F.arcOK_of e4 e5 (gadj_v _ _ _ _ (by omega) rfl)

theorem arc_R (q ι : ℕ) (hc : F.crossesB q ι = true) (hlast : ∀ q'', q < q'' → F.crossesB q'' ι = false) :
    F.arcOK (F.tlU (6, q, ι, F.lowIdx ι)) (F.hdU (6, q, ι, F.lowIdx ι)) := by
  have ho := F.crosses_owner_lt q ι hc
  have hq := (F.crosses_lt q ι hc).1
  have hr := F.rungCh_owner_rng q ι hc
  have hrl := F.rng_lt ι
  have hdi := F.down_iff ι
  have hYb : 3 ≤ F.Yb := by simp [Yb, ay_eq]
  have hy := F.yEnd_last q ι (fun x h => hlast x h)
  simp only [tlU, hdU, tl0, hd0, lowIdx, botV, vL, vR]
  rcases hd : F.down ι
  · simp only [Bool.false_eq_true, if_false, if_true]
    have : F.rng ι = 1 ∨ F.rng ι = 3 := by
      have : ¬ (F.rng ι % 2 = 0) := fun h => by rw [← hdi] at h; rw [h] at hd; exact absurd hd (by simp)
      omega
    refine F.arcOK_of (F.fin_lst _ _ (by omega) (by omega)) (F.R_fst_up q ι hd) ?_
    rcases this with h | h <;> rw [h] at hr ⊢ <;> simp only [finL, fTop, Nat.reduceAdd, Nat.reduceSub] <;>
      rw [hr, hy] <;> exact gadj_v _ _ _ _ (by omega) rfl
  · simp only [if_true]
    have : F.rng ι = 0 ∨ F.rng ι = 2 := by have := hdi.1 hd; omega
    refine F.arcOK_of (F.R_lst_down q ι hc hd) (F.fin_fst _ _ (by omega) (by omega)) ?_
    rcases this with h | h <;> rw [h] at hr ⊢ <;> simp only [finF, fTop, Nat.reduceAdd, Nat.reduceSub] <;>
      rw [hr, hy] <;> exact gadj_v _ _ _ _ (by omega) rfl


/-! ### every final-stage arc is a unit grid edge -/

theorem arcs_final (e : Code) (he : F.presE F.NN 0 e) : F.arcOK (F.tlU e) (F.hdU e) := by
  obtain ⟨k, a, b, x⟩ := e
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | omega | (simp [presE] at he)
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨ha, hb, rfl, -⟩ := he; exact F.arc_oval a b ha hb
  · obtain ⟨ha, rfl, rfl⟩ := he; exact F.arc_conn a ha
  · obtain ⟨ha, hb, hx, h0⟩ := he
    have hx0 : x ≠ 0 := by
      rcases h0 with h0 | h0
      · exact h0
      · exact absurd (Or.inl (F.slotLine_lt a b ha hb)) h0
    exact F.arc_slot a b x ha hb (by omega) hx
  · obtain ⟨ha, hb, hx⟩ := he; exact F.arc_loop a b x ha hb hx
  · obtain ⟨ha, rfl, hx⟩ := he; exact F.arc_P a x ha hx
  · obtain ⟨hx, hl, hr⟩ := he
    rcases hl with ⟨rfl, ha, -⟩ | ⟨hb1, hc, -⟩
    · by_cases hx4 : x < 4
      · exact F.arc_fin_ext a x ha hx4
      · refine F.arc_fin_int a x ha (by omega) hx (fun h10 q'' => ?_)
        by_contra hcr
        have hcr' : F.crossesB q'' (F.rungCh a (x - 10)) = true := by simpa using hcr
        exact hr ⟨rfl, Or.inr ⟨h10, hx, q'', hcr', Or.inl (F.crosses_lt _ _ hcr').1⟩⟩
    · obtain ⟨ι, rfl⟩ : ∃ ι, b = ι + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hc
      by_cases hx4 : x < 4
      · exact F.arc_seg_ext a ι x hc hx4
      · exact F.arc_seg_int a ι x hc (by omega) hx
  · obtain ⟨hc, -, h⟩ := he
    have ha := (F.crosses_lt a b hc).1
    rcases h with ⟨rfl, hno⟩ | ⟨-, rfl, -⟩
    · refine F.arc_R a b hc (fun q'' hq'' => ?_)
      by_contra hcr
      have hcr' : F.crossesB q'' b = true := by simpa using hcr
      exact hno ⟨q'', hq'', hcr', Or.inl (F.crosses_lt _ _ hcr').1⟩
    · omega

end PCNF
end PlanarHC


/-- marker for part 3 of the planar Hamiltonian cycle reduction -/
def PlanarHC_part3 : Unit := ()


