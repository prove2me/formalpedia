-- Prove2me | Definitions.hex_bd.hex_d5.Def_PlanarHC_part4
-- name    : PlanarHC_part4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T09:39:19.088785+00:00
-- url     : https://prove2.me/theorems/bdd59425-6538-47ea-822a-630394a7f248
-- title:
--   Planar Hamiltonian cycle reduction, part 4 of 6
-- statement:
--   Part 4 of 6 of a self-contained, sorry-free formalization of the NP-hardness of Hamiltonian Cycle on planar graphs (Garey–Johnson–Tarjan 1976, Plesník 1979). This part contains the owner decoder (wires are disjoint), the wire graph, its grid embedding (planarity via the all-red grid) and the output graph on Fin n with Sat iff Hamiltonian.
--
--   The parts are compiled separately only to respect the per-file compilation time limit; part 6 proves the statement of `TermCycDich.planar_hamiltonian_np_hard`.
--
--   **Formalization Note** The declaration `PlanarHC_part4` is a marker; the content lives in the namespaces `PlanarHC`, `PlanarHC.PCNF`, `PlanarHC.Comp`, `PlanarHC.Parse`, `PlanarHC.Conv` and `PlanarHC.Final`.
-- source:
--   M. R. Garey, D. S. Johnson, R. E. Tarjan, The planar Hamiltonian circuit problem is NP-complete, SIAM J. Comput. 5(4) (1976) 704-714; J. Plesník, The NP-completeness of the Hamiltonian cycle problem in planar digraphs with degree bound two, Inform. Process. Lett. 8 (1979) 199-201; cited in Bentert-Cavallaro-Wiederrecht, A Dichotomy for Terminal Cyclability, arXiv:2611.06234, p.67.

import Definitions.hex_59.hex_f4.Def_RobertsonSeymour1986_GM5_IsPlanar
import Mathlib
import Theorems.hex_d1.hex_e6.Thm_TermCycDich_all_red_grid
import Definitions.hex_13.hex_4c.Def_PlanarHC_part3

set_option maxHeartbeats 1000000

-- ===== Decode =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
namespace PCNF
open Runs
variable (F : PCNF)

/-! ### the owner decoder: every grid point used by a wire is decoded to that wire -/

def junk : Code := (15, 0, 0, 0)

/-- the literal column whose block contains `x` -/
def colAt (x : ℕ) : ℕ := (maxBelow (fun c => decide (F.Xc c ≤ x)) F.CC).getD 0

/-- the channel whose column is `x` -/
def chanAt (x : ℕ) : Option ℕ :=
  if F.colAt x < F.CC ∧ F.Xc (F.colAt x) ≤ x ∧ x - F.Xc (F.colAt x) < 32 * F.DD (F.colAt x) ∧
      (x - F.Xc (F.colAt x)) % 8 = 4 then
    some (F.colAt x * F.WW + (x - F.Xc (F.colAt x)) / 8) else none

/-- first channel threaded by line `q` to the right of `x` -/
def nextX (q x : ℕ) : Option ℕ := minIn (fun ι => F.crossesB q ι && decide (x < F.Xch ι)) 0 F.II
/-- last channel threaded by line `q` to the left of `x` -/
def prevX (q x : ℕ) : Option ℕ := maxBelow (fun ι => F.crossesB q ι && decide (F.Xch ι < x)) F.II
/-- last line threading channel `ι` whose relay starts at or above row `y` -/
def crossAbove (ι y : ℕ) : Option ℕ := maxBelow (fun q2 => F.crossesB q2 ι && decide (ay q2 + 3 ≤ y)) F.NN

/-- ladder wire of line `q` at row offset `r ≤ 3` and abscissa `x` -/
def ladDec (q r x : ℕ) : Code :=
  let prv := F.prevX q x
  let slot := prv.isNone
  let dn : Bool := match prv with | some ι' => F.down ι' | none => false
  let k := if dn then r + 1 else 4 - r
  let Xp := match prv with | some ι' => F.Xch ι' | none => XS
  match F.nextX q x with
  | none => vL q 0 (if slot ∧ x = XS + 1 ∧ r = 2 then 0 else if slot ∧ x = XS + 1 ∧ r = 1 then 3 else k - 1)
  | some ι => vL q (ι + 1)
      (if slot ∧ x = XS + 1 ∧ r = 2 then 0 else if slot ∧ x = XS + 1 ∧ r = 1 then 3 else
        if k % 2 = 1 then (if x + 4 ≤ F.Xch ι then k - 1 else k + 3)
        else (if (if slot then (if k = 2 then XS + 5 else XS + 3) else Xp + 4) ≤ x then k + 3 else k - 1))

/-- vertical wires (relays, corner legs) in the line region -/
def vertDec (x y : ℕ) : Code :=
  match F.chanAt x with
  | none => junk
  | some ι => match F.crossAbove ι y with
    | some q2 => vR q2 ι
    | none => vL (F.owner ι) 0 (F.rng ι)

/-- the line region `3 ≤ y < Yb` -/
def lineDec (x y : ℕ) : Code :=
  let q := (y - 3) / 6
  let r := (y - 3) % 6
  if r ≤ 3 ∧ x ≤ F.Xch (F.rungCh q (3 - r)) then
    match F.chanAt x with
    | some ι => if F.crossesB q ι then (if r = 0 then F.above q ι else if r = 3 then vR q ι else junk)
        else F.ladDec q r x
    | none => F.ladDec q r x
  else F.vertDec x y

/-- the funnel region `Yb ≤ y ≤ Zb` -/
def funDec (x y : ℕ) : Code :=
  let c := F.colAt x
  let D := F.DD c
  let L := F.Lc c
  let bot := fun p => F.botV (c * F.WW + p)
  let zr := fun p => if p < 2 * D then F.Zb - p else F.Zb - (4 * D - 1 - p)
  if x = L ∧ F.Zb - y < 2 * D then bot (F.Zb - y)
  else if x = L + 1 ∧ F.Zb - y < 2 * D then bot (4 * D - 1 - (F.Zb - y))
  else if F.Xc c ≤ x ∧ x - F.Xc c < 32 * D ∧ (x - F.Xc c) % 8 = 4 ∧ y ≤ zr ((x - F.Xc c) / 8) then
    bot ((x - F.Xc c) / 8)
  else if F.Zb - y < 2 * D ∧ x < L then bot (F.Zb - y)
  else bot (4 * D - 1 - (F.Zb - y))

/-- the bottom wire row `y = Zb + 1` -/
def vcDec (x : ℕ) : Code :=
  match maxBelow (fun c => decide (F.Lc c < x)) F.CC with
  | some c => vVC (2 * F.n - 1 - c)
  | none => vVC (2 * F.n)

/-- the primary ladders, rows `Zb + 2 .. Zb + 5` -/
def pDec (x y : ℕ) : Code :=
  let i := F.n - 1 - F.colAt (x + 1) / 2
  let L := F.PL i
  let Lp := F.PLp i
  let z := F.Zb
  vP i (if y = z + 2 then (if x ≤ Lp then 4 else if x ≤ L - 3 then 7 else if x ≤ L then 3 else 0)
    else if y = z + 3 then (if x = Lp then 5 else if x + 1 = Lp then 4 else if x ≤ Lp + 3 then 6
      else if x ≤ L then 2 else if x = L + 1 then 1 else 0)
    else if y = z + 4 then (if x + 1 = Lp then 4 else if x + 1 ≤ L then 5 else if x ≤ L + 1 then 1 else 0)
    else (if x ≤ Lp + 1 then 4 else 0))

/-- the slot columns `XS - 3 .. XS - 1` -/
def deDec (x y : ℕ) : Code :=
  let q := (y - 3) / 6
  let r := (y - 3) % 6
  let p := F.NN - 1 - q
  let j := p / F.M
  let kk := p % F.M
  if x = XS - 1 then (if r = 1 then vEV j kk else vDV j kk)
  else if x = XS - 2 then (if r ≤ 1 then vEV j kk else vDV j kk)
  else vDV j 0

def own (pt : ℕ × ℕ) : Code :=
  let x := pt.1
  let y := pt.2
  if y = YTop ∧ XS ≤ x ∧ x ≤ F.XR then vSV F.NN
  else if x = F.XR ∧ YTop < y then vSV F.NN
  else if x = XS then
    (if y ≤ ay 0 + 1 then vSV F.NN else if F.Yb ≤ y then vSV 0
     else if 2 ≤ (y - 3) % 6 then vSV (F.NN - 1 - (y - 3) / 6) else vSV (F.NN - (y - 3) / 6))
  else if x < XS then F.deDec x y
  else if y = F.Zb + 1 then F.vcDec x
  else if F.Zb + 2 ≤ y then F.pDec x y
  else if F.Yb ≤ y then F.funDec x y
  else F.lineDec x y


/-! ### helper facts -/

theorem Xc_succ_eq (c : ℕ) : F.Xc (c + 1) = F.Lc c + 16 * F.DD c + 8 := by
  rw [F.Xc_succ]; unfold Lc; omega

theorem Xc_lt_of (c c' : ℕ) (h : c < c') : F.Xc c + 32 * F.DD c + 8 ≤ F.Xc c' := F.Xc_le c c' h

theorem Lc_le_XR (c : ℕ) (hc : c < F.CC) : F.Lc c + 16 * F.DD c + 10 ≤ F.XR := by
  have := F.Xc_mono (c + 1) F.CC (by omega)
  have := F.Xc_succ_eq c
  unfold XR; omega

theorem colAt_eq (c x : ℕ) (hc : c < F.CC) (h1 : F.Xc c ≤ x) (h2 : c + 1 < F.CC → x < F.Xc (c + 1)) :
    F.colAt x = c := by
  unfold colAt
  rw [(maxBelow_spec _ _ _).2 ⟨hc, by simpa using h1, fun y hy hy2 => ?_⟩]; · rfl
  have := F.Xc_mono (c + 1) y (by omega)
  have := h2 (by omega)
  simp; omega

theorem chanAt_Xch (ι : ℕ) (hv : F.valid ι) : F.chanAt (F.Xch ι) = some ι := by
  have hb := F.Xch_bounds ι hv
  have hW := F.valid_WW ι hv
  have e := F.chC_chP ι
  have hcol : F.colAt (F.Xch ι) = F.chC ι := by
    apply F.colAt_eq _ _ hv.1 (by omega)
    intro _; rw [F.Xc_succ]; omega
  have hx : F.Xch ι - F.Xc (F.chC ι) = 8 * F.chP ι + 4 := by unfold Xch; omega
  unfold chanAt; rw [hcol, hx, if_pos ⟨hv.1, by unfold Xch; omega, by have := hv.2; omega, by omega⟩]
  congr 1; rw [show (8 * F.chP ι + 4) / 8 = F.chP ι by omega]; exact e

theorem chanAt_some (x ι : ℕ) (h : F.chanAt x = some ι) : F.valid ι ∧ F.Xch ι = x := by
  unfold chanAt at h
  split_ifs at h with hh
  obtain ⟨h1, h2, h3, h4⟩ := hh
  simp only [Option.some.injEq] at h
  have hD := F.DD_le (F.colAt x)
  have hp : (x - F.Xc (F.colAt x)) / 8 < F.WW := by unfold WW; omega
  have hc := F.chC_mk (F.colAt x) _ hp
  have hpp := F.chP_mk (F.colAt x) _ hp
  rw [h] at hc hpp
  refine ⟨⟨by rw [hc]; exact h1, by rw [hc, hpp]; omega⟩, ?_⟩
  unfold Xch; rw [hc, hpp]; omega

theorem chanAt_none (x : ℕ) (h : ∀ ι, F.valid ι → F.Xch ι ≠ x) : F.chanAt x = none := by
  rcases hc : F.chanAt x with _ | ι
  · rfl
  · obtain ⟨hv, he⟩ := F.chanAt_some x ι hc; exact absurd he (h ι hv)

/-! ### simple regions -/

theorem XR_ge : 12 ≤ F.XR := by unfold XR; have := F.Xc_ge F.CC; omega

theorem own_svN (pt : ℕ × ℕ) (h : pt ∈ F.wlist (1, F.NN, 0, 0)) : F.own pt = vSV F.NN := by
  have hXS := XS_eq; have hYT := YTop_eq; have hXR := F.XR_ge
  have hZ := F.Zb_eq
  simp only [wlist, lt_irrefl, if_false, List.mem_append] at h
  obtain ⟨x, y⟩ := pt
  rw [mem_vB _ _ _ (by simp [ay_eq, YTop]), mem_hF, mem_vF] at h
  simp only [ay_eq] at h
  unfold own; dsimp only
  rcases h with (h | h) | h
  · by_cases hy : y = YTop
    · rw [if_pos ⟨hy, by omega, by omega⟩]
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by simp [ay_eq]; omega)]
  · rw [if_pos ⟨by omega, by omega, by omega⟩]
  · rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩]

theorem own_sv (p : ℕ) (hp : p < F.NN) (pt : ℕ × ℕ) (h : pt ∈ F.wlist (1, p, 0, 0)) :
    F.own pt = vSV p := by
  have hXS := XS_eq; have hYT := YTop_eq; have hXR := F.XR_ge
  have hZ := F.Zb_eq
  have hYb : F.Yb = 3 + 6 * F.NN := rfl
  simp only [wlist, if_pos hp] at h
  obtain ⟨x, y⟩ := pt
  have hy : ay (F.NN - 1 - p) + 2 + 3 < (if 1 ≤ p then ay (F.NN - p) + 1 else F.Zb + 1) + 1 := by
    split_ifs <;> simp only [ay_eq] <;> omega
  rw [mem_vB _ _ _ (by omega)] at h
  obtain ⟨hx, h1, h2⟩ := h
  simp only at hx h1 h2; subst hx
  have key : 6 * (F.NN - 1 - p) + 5 ≤ y ∧ (1 ≤ p → y ≤ 6 * (F.NN - 1 - p) + 10) ∧ y ≤ F.Zb + 1 := by
    by_cases hp1 : 1 ≤ p
    · rw [if_pos hp1] at h1 h2 hy; simp only [ay_eq] at h1 h2 hy; omega
    · rw [if_neg hp1] at h1 h2 hy; simp only [ay_eq] at h1 h2 hy; omega
  unfold own; dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by simp only [ay_eq]; omega)]
  by_cases hyb : F.Yb ≤ y
  · rw [if_pos hyb]; congr 1; by_contra hp0; have := key.2.1 (by omega); omega
  · rw [if_neg hyb]; split_ifs <;> congr 1 <;> omega

theorem own_ev (j k : ℕ) (hj : j < F.J) (hk : k < F.M) (pt : ℕ × ℕ) (h : pt ∈ F.wlist (3, j, k, 0)) :
    F.own pt = vEV j k := by
  have hXS := XS_eq; have hXR := F.XR_ge
  have hs := F.slot_lt j k hj hk
  have hM := F.hM
  simp only [wlist, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
  have hq : (F.NN - 1 - (F.NN - 1 - (j * F.M + k))) = j * F.M + k := by omega
  have hdiv : (j * F.M + k) / F.M = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hk]; simp
  have hmod : (j * F.M + k) % F.M = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  unfold own deDec; simp only [ay_eq] at h
  rcases h with rfl | rfl | rfl <;> dsimp only <;>
    simp only [show ∀ a : ℕ, (3 + 6 * a - 3) / 6 = a from fun a => by omega,
      show ∀ a : ℕ, (3 + 6 * a + 1 - 3) / 6 = a from fun a => by omega,
      show ∀ a : ℕ, (3 + 6 * a - 3) % 6 = 0 from fun a => by omega,
      show ∀ a : ℕ, (3 + 6 * a + 1 - 3) % 6 = 1 from fun a => by omega, hq, hdiv, hmod] <;>
    split_ifs <;> first | (exfalso; omega) | rfl


theorem div_M_eq (j p : ℕ) (h1 : j * F.M ≤ p) (h2 : p < j * F.M + F.M) : p / F.M = j := by
  exact Nat.div_eq_of_lt_le h1 (by rw [Nat.add_mul]; omega)

theorem own_dv (j k : ℕ) (hj : j < F.J) (hk : k < F.M) (pt : ℕ × ℕ) (h : pt ∈ F.wlist (2, j, k, 0)) :
    F.own pt = vDV j k := by
  have hXS := XS_eq; have hXR := F.XR_ge
  have hs := F.slot_lt j k hj hk
  have hM := F.hM
  have hdiv : ∀ p, j * F.M ≤ p → p < j * F.M + F.M → p / F.M = j := fun p h1 h2 => F.div_M_eq j p h1 h2
  have hmod : (j * F.M + k) % F.M = k := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have hdk := hdiv (j * F.M + k) (by omega) (by omega)
  obtain ⟨x, y⟩ := pt
  unfold own deDec; dsimp only
  simp only [wlist] at h
  split_ifs at h with hk1
  · rw [List.mem_append, List.mem_singleton, mem_vF] at h
    simp only [Prod.mk.injEq, ay_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos rfl]
      have e1 : (3 + 6 * (F.NN - 1 - (j * F.M + k)) + 2 - 3) / 6 = F.NN - 1 - (j * F.M + k) := by omega
      have e2 : (3 + 6 * (F.NN - 1 - (j * F.M + k)) + 2 - 3) % 6 = 2 := by omega
      rw [e1, e2, show F.NN - 1 - (F.NN - 1 - (j * F.M + k)) = j * F.M + k by omega, hdk, hmod]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_pos rfl]
      have e1 : (y - 3) / 6 = F.NN - 1 - (j * F.M + k) := by omega
      have e2 : ¬ ((y - 3) % 6 ≤ 1) := by omega
      rw [e1, if_neg e2, show F.NN - 1 - (F.NN - 1 - (j * F.M + k)) = j * F.M + k by omega, hdk, hmod]
  · have hk0 : k = 0 := by omega
    subst hk0
    have hs2 := F.slot_lt j (F.M - 1) hj (by omega)
    have hlen : ay (F.NN - 1 - (j * F.M + 0)) + 2 - ay (F.NN - 1 - (j * F.M + F.M - 1)) + 1 ≤
        ay (F.NN - 1 - (j * F.M + 0)) + 2 + 1 := by omega
    rw [List.mem_append, mem_vB _ _ _ hlen] at h
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq, ay_eq] at h
    simp only [ay_eq] at hlen
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, h1, h2⟩
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos rfl]
      have e1 : (3 + 6 * (F.NN - 1 - (j * F.M + 0)) + 2 - 3) / 6 = F.NN - 1 - (j * F.M + 0) := by omega
      have e2 : (3 + 6 * (F.NN - 1 - (j * F.M + 0)) + 2 - 3) % 6 = 2 := by omega
      rw [e1, e2, show F.NN - 1 - (F.NN - 1 - (j * F.M + 0)) = j * F.M + 0 by omega, hdk, hmod]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_pos rfl]
      have e1 : (3 + 6 * (F.NN - 1 - (j * F.M + 0)) + 2 - 3) / 6 = F.NN - 1 - (j * F.M + 0) := by omega
      have e2 : ¬ ((3 + 6 * (F.NN - 1 - (j * F.M + 0)) + 2 - 3) % 6 ≤ 1) := by omega
      rw [e1, if_neg e2, show F.NN - 1 - (F.NN - 1 - (j * F.M + 0)) = j * F.M + 0 by omega, hdk, hmod]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_neg (by omega)]
      congr 1
      exact hdiv _ (by omega) (by omega)


theorem Lc_lt (c c' : ℕ) (h : c < c') : F.Lc c + 16 * F.DD c + 8 ≤ F.Lc c' := by
  have := F.Xc_mono (c + 1) c' (by omega)
  have := F.Xc_succ_eq c
  unfold Lc at *; omega

theorem portCol_s (s : ℕ) (hs : s < 2 * F.n) : F.portCol (s / 2) (s % 2) = 2 * F.n - 1 - s := by
  unfold portCol; split_ifs <;> omega

theorem vcDec_eq (c x : ℕ) (hc : c < F.CC) (h1 : F.Lc c < x) (h2 : c + 1 < F.CC → x ≤ F.Lc (c + 1)) :
    F.vcDec x = vVC (2 * F.n - 1 - c) := by
  unfold vcDec
  rw [(maxBelow_spec _ _ _).2 ⟨hc, by simpa using h1, fun y hy hy2 => ?_⟩]
  have := F.Lc_lt (c + 1) y
  have := h2 (by omega)
  rcases Nat.lt_or_eq_of_le (show c + 1 ≤ y by omega) with h | h
  · have := F.Lc_lt (c + 1) y h; simp; omega
  · subst h; simp; omega

theorem vcDec_none (x : ℕ) (h : F.CC = 0 ∨ x ≤ F.Lc 0) : F.vcDec x = vVC (2 * F.n) := by
  unfold vcDec
  rw [(maxBelow_none _ _).2 (fun y hy => ?_)]
  rcases h with h | h
  · omega
  · rcases Nat.eq_zero_or_pos y with rfl | hy0
    · simp; omega
    · have := F.Lc_lt 0 y hy0; simp; omega

theorem own_vc (t : ℕ) (ht : t ≤ 2 * F.n) (pt : ℕ × ℕ) (h : pt ∈ F.wlist (0, t, 0, 0)) :
    F.own pt = vVC t := by
  have hXS := XS_eq; have hXR := F.XR_ge
  have hg := F.vc_gap t ht
  have hCC : F.CC = 2 * F.n := rfl
  simp only [wlist] at h
  rw [mem_hB _ _ _ (by omega)] at h
  obtain ⟨x, y⟩ := pt
  obtain ⟨hy, h1, h2⟩ := h
  simp only at hy h1 h2; subst hy
  have hin : F.vcIn t ≤ F.XR - 1 := by
    unfold vcIn; split_ifs
    · omega
    · have := F.Lc_le_XR (F.portCol ((t - 1) / 2) ((t - 1) % 2)) (by unfold portCol CC; split_ifs <;> omega)
      omega
  have hout : XS + 1 ≤ F.vcOut t := by
    unfold vcOut; split_ifs
    · omega
    · have := F.Lc_ge (F.portCol (t / 2) (t % 2)); omega
  unfold own; dsimp only
  rw [if_neg (by rw [YTop_eq, F.Zb_eq]; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl]
  by_cases ht2 : t = 2 * F.n
  · subst ht2
    rw [F.vcDec_none]
    rcases Nat.eq_zero_or_pos F.n with hn | hn
    · left; omega
    · right; unfold vcIn at h1 h2; rw [if_neg (by omega)] at h1 h2
      rw [F.portCol_s _ (by omega), show 2 * F.n - 1 - (2 * F.n - 1) = 0 by omega] at h1 h2; omega
  · have hv : F.vcOut t = F.Lc (2 * F.n - 1 - t) + 1 := by
      unfold vcOut; rw [if_neg ht2, F.portCol_s _ (by omega)]
    rw [hv] at h2 hg
    rw [F.vcDec_eq (2 * F.n - 1 - t) x (by omega) (by omega) ?_, show 2 * F.n - 1 - (2 * F.n - 1 - t) = t by omega]
    intro hc1
    unfold vcIn at h1 h2
    rw [if_neg (by omega), F.portCol_s _ (by omega), show 2 * F.n - 1 - (t - 1) = 2 * F.n - 1 - t + 1 by omega]
      at h1 h2
    omega


theorem pDec_i (i x : ℕ) (hi : i < F.n) (h1 : F.PLp i ≤ x + 1) (h2 : x ≤ F.PL i + 2) :
    F.n - 1 - F.colAt (x + 1) / 2 = i := by
  have hCC : F.CC = 2 * F.n := rfl
  set c0 := 2 * (F.n - 1 - i) with hc0
  have hL : F.PL i = F.Lc (c0 + 1) := rfl
  have hLp : F.PLp i = F.Lc c0 := rfl
  have hs1 := F.Xc_succ_eq c0
  have hs2 := F.Xc_succ_eq (c0 + 1)
  have hcol : F.colAt (x + 1) = c0 ∨ F.colAt (x + 1) = c0 + 1 := by
    by_cases hx : x + 1 < F.Xc (c0 + 1)
    · left; apply F.colAt_eq _ _ (by omega) (by unfold PLp Lc at *; omega) (fun _ => hx)
    · right; apply F.colAt_eq _ _ (by omega) (by omega)
      intro _; unfold PL Lc at *; omega
  rcases hcol with h | h <;> rw [h] <;> omega

def pTab (i a b : ℕ) : ℕ :=
  if b = F.Zb + 2 then (if a ≤ F.PLp i then 4 else if a ≤ F.PL i - 3 then 7
        else if a ≤ F.PL i then 3 else 0)
      else if b = F.Zb + 3 then (if a = F.PLp i then 5 else if a + 1 = F.PLp i then 4
        else if a ≤ F.PLp i + 3 then 6 else if a ≤ F.PL i then 2 else if a = F.PL i + 1 then 1 else 0)
      else if b = F.Zb + 4 then (if a + 1 = F.PLp i then 4 else if a + 1 ≤ F.PL i then 5
        else if a ≤ F.PL i + 1 then 1 else 0)
      else (if a ≤ F.PLp i + 1 then 4 else 0)

theorem own_preg (i a b : ℕ) (hi : i < F.n) (hb1 : F.Zb + 2 ≤ b) (hb2 : b ≤ F.Zb + 5)
    (ha1 : F.PLp i ≤ a + 1) (ha2 : a ≤ F.PL i + 2) : F.own (a, b) = vP i (F.pTab i a b) := by
  have hXS := XS_eq; have hXR := F.XR_ge
  have hg := F.PL_gap i
  have hLX := F.Lc_le_XR (2 * (F.n - 1 - i) + 1) (by unfold CC; omega)
  have hZ := F.Zb_eq
  have hL : F.PL i = F.Lc (2 * (F.n - 1 - i) + 1) := rfl
  rw [← hL] at hLX
  unfold own pDec; dsimp only
  rw [if_neg (by rw [YTop_eq]; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos hb1, F.pDec_i i a hi ha1 ha2]
  rfl

set_option maxHeartbeats 2000000 in
theorem own_P (i x : ℕ) (hi : i < F.n) (hx : x < 8) (pt : ℕ × ℕ) (h : pt ∈ F.wlist (4, i, 0, x)) :
    F.own pt = vP i x := by
  have hg := F.PL_gap i
  have hL : F.PL i = F.Lc (2 * (F.n - 1 - i) + 1) := rfl
  have hLp : F.PLp i = F.Lc (2 * (F.n - 1 - i)) := rfl
  simp only [wlist] at h
  rw [← hL, ← hLp] at h
  obtain ⟨px, py⟩ := pt
  have hreg := fun a b hb1 hb2 ha1 ha2 => F.own_preg i a b hi hb1 hb2 ha1 ha2
  interval_cases x <;> simp only [↓reduceIte, Nat.reduceEqDiff] at h
  · rw [List.append_assoc, List.mem_append, List.mem_singleton, List.mem_append, mem_vF,
      mem_hB _ _ _ (by omega)] at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
      rw [hreg _ _ (by omega) (by omega) (by omega) (by omega)] <;> unfold pTab <;> split_ifs <;> first | (exfalso; omega) | rfl
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [hreg _ _ (by omega) (by omega) (by omega) (by omega)] <;> unfold pTab <;> split_ifs <;> first | (exfalso; omega) | rfl
  · rw [mem_hB _ _ _ (by omega)] at h
    obtain ⟨rfl, h1, h2⟩ := h
    rw [hreg _ _ (by omega) (by omega) (by omega) (by omega)]; unfold pTab; split_ifs <;> first | (exfalso; omega) | rfl
  · rw [mem_hF] at h
    obtain ⟨rfl, h1, h2⟩ := h
    rw [hreg _ _ (by omega) (by omega) (by omega) (by omega)]; unfold pTab; split_ifs <;> first | (exfalso; omega) | rfl
  · rw [List.mem_append, List.mem_append, mem_hB _ _ _ (by omega), mem_vB _ _ _ (by omega),
      List.mem_singleton] at h
    simp only [Prod.mk.injEq] at h
    rcases h with (⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩) | ⟨rfl, rfl⟩ <;>
      rw [hreg _ _ (by omega) (by omega) (by omega) (by omega)] <;> unfold pTab <;> split_ifs <;> first | (exfalso; omega) | rfl
  · rw [List.mem_append, List.mem_singleton, mem_hF] at h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, h1, h2⟩ <;>
      rw [hreg _ _ (by omega) (by omega) (by omega) (by omega)] <;> unfold pTab <;> split_ifs <;> first | (exfalso; omega) | rfl
  · rw [mem_hB _ _ _ (by omega)] at h
    obtain ⟨rfl, h1, h2⟩ := h
    rw [hreg _ _ (by omega) (by omega) (by omega) (by omega)]; unfold pTab; split_ifs <;> first | (exfalso; omega) | rfl
  · rw [mem_hF] at h
    obtain ⟨rfl, h1, h2⟩ := h
    rw [hreg _ _ (by omega) (by omega) (by omega) (by omega)]; unfold pTab; split_ifs <;> first | (exfalso; omega) | rfl


/-! ### funnels -/

theorem funDec_bot (c p a b : ℕ) (hc : c < F.CC) (hp : p < 4 * F.DD c) (hZb : F.Yb ≤ b) (hbZ : b ≤ F.Zb)
    (hD : 2 * F.DD c ≤ F.Zb)
    (h : (a = F.Xc c + 8 * p + 4 ∧ b ≤ (if p < 2 * F.DD c then F.Zb - p else F.Zb - (4 * F.DD c - 1 - p))) ∨
      (p < 2 * F.DD c ∧ b = F.Zb - p ∧ F.Xc c + 8 * p + 4 < a ∧ a ≤ F.Lc c) ∨
      (2 * F.DD c ≤ p ∧ b = F.Zb - (4 * F.DD c - 1 - p) ∧ F.Lc c + 1 ≤ a ∧ a < F.Xc c + 8 * p + 4)) :
    F.funDec a b = F.botV (c * F.WW + p) := by
  have hL : F.Lc c = F.Xc c + 16 * F.DD c := rfl
  have hs := F.Xc_succ_eq c
  have hcol : F.colAt a = c := by
    apply F.colAt_eq _ _ hc (by omega)
    intro _; rw [hs]; omega
  unfold funDec; dsimp only; rw [hcol]
  rcases h with ⟨rfl, hb⟩ | ⟨hp2, rfl, h1, h2⟩ | ⟨hp2, rfl, h1, h2⟩
  · rw [if_neg (by omega), if_neg (by omega), if_pos]
    · congr 2; omega
    · refine ⟨by omega, by omega, by omega, ?_⟩
      rw [show (F.Xc c + 8 * p + 4 - F.Xc c) / 8 = p by omega]; exact hb
  · by_cases ha : a = F.Lc c
    · rw [if_pos ⟨ha, by omega⟩]; congr 2; omega
    rw [if_neg (by omega), if_neg (by omega), if_neg, if_pos ⟨by omega, by omega⟩]
    · congr 2; omega
    · rintro ⟨-, h3, h4, h5⟩
      split_ifs at h5 <;> omega
  · by_cases ha : a = F.Lc c + 1
    · rw [if_neg (by omega), if_pos ⟨ha, by omega⟩]; congr 2; omega
    rw [if_neg (by omega), if_neg (by omega), if_neg, if_neg (by omega)]
    · congr 2; omega
    · rintro ⟨-, h3, h4, h5⟩
      split_ifs at h5 <;> omega


theorem botV_rung (q r : ℕ) (hq : q < F.NN) (hr : r < 4) :
    F.botV (F.col q * F.WW + F.chP (F.rungCh q r)) = vL q 0 (4 + r) := by
  have e := F.chC_chP (F.rungCh q r)
  rw [F.rungCh_chC q r hq hr] at e
  rw [e]; unfold botV; rw [F.rungCh_owner q r hq hr, F.rungCh_rng q r hq hr]

theorem own_regFun (a b : ℕ) (hb1 : F.Yb ≤ b) (hb2 : b ≤ F.Zb) (ha1 : XS < a) (ha2 : a < F.XR) :
    F.own (a, b) = F.funDec a b := by
  have hZ := F.Zb_eq
  have hYb : F.Yb = 3 + 6 * F.NN := rfl
  unfold own; dsimp only
  rw [if_neg (by rw [YTop_eq]; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos hb1]

theorem own_fun (q x : ℕ) (hq : q < F.NN) (hx4 : 4 ≤ x) (hx : x < 8) (pt : ℕ × ℕ)
    (h : pt ∈ F.wlist (5, q, 0, x)) : F.own pt = vL q 0 x := by
  have hXS := XS_eq
  set k := x - 3 with hk
  have hc := F.rungCh_chC q (k - 1) hq (by omega)
  have hp := F.rungCh_chP q (k - 1) hq (by omega)
  have hlt := rpos_lt _ _ (k - 1) (F.rank_lt_DD q hq) (by omega)
  have hDN := F.DD_le (F.col q)
  have hZ : F.Zb = F.Yb + 2 * F.NN := rfl
  have hYb : F.Yb = 3 + 6 * F.NN := rfl
  have hcc := F.col_lt q hq
  have hX : F.Xch (F.rungCh q (k - 1)) = F.Xc (F.col q) + 8 * F.chP (F.rungCh q (k - 1)) + 4 := by
    unfold Xch; rw [hc]
  have hL : F.Lc (F.col q) = F.Xc (F.col q) + 16 * F.DD (F.col q) := rfl
  have hLX := F.Lc_le_XR (F.col q) hcc
  have hXc := F.Xc_ge (F.col q)
  rw [← hp] at hlt
  have hbot : F.botV (F.col q * F.WW + F.chP (F.rungCh q (k - 1))) = vL q 0 x := by
    rw [F.botV_rung q (k - 1) hq (by omega)]; congr 2; omega
  have hmem : pt ∈ F.funList q k := by
    simp only [wlist, if_true, show ¬ (x < 4) by omega, if_false] at h
    split_ifs at h
    · exact List.mem_reverse.1 h
    · exact h
  obtain ⟨a, b⟩ := pt
  unfold funList at hmem; dsimp only at hmem
  rw [← hbot]
  split_ifs at hmem with hpos
  · rw [List.mem_append, mem_vF, mem_hF] at hmem
    simp only at hmem
    rcases hmem with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · rw [F.own_regFun _ _ h1 (by omega) (by omega) (by omega)]
      exact F.funDec_bot _ _ _ _ hcc (by omega) h1 (by omega) (by omega) (Or.inl ⟨by omega, by rw [if_pos hpos]; omega⟩)
    · rw [F.own_regFun _ _ (by omega) (by omega) (by omega) (by omega)]
      exact F.funDec_bot _ _ _ _ hcc (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inl ⟨hpos, rfl, by omega, by omega⟩))
  · rw [List.mem_append, mem_vF, mem_hB _ _ _ (by omega)] at hmem
    simp only at hmem
    rcases hmem with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · rw [F.own_regFun _ _ h1 (by omega) (by omega) (by omega)]
      exact F.funDec_bot _ _ _ _ hcc (by omega) h1 (by omega) (by omega) (Or.inl ⟨by omega, by rw [if_neg hpos]; omega⟩)
    · rw [F.own_regFun _ _ (by omega) (by omega) (by omega) (by omega)]
      exact F.funDec_bot _ _ _ _ hcc (by omega) (by omega) (by omega) (by omega) (Or.inr (Or.inr ⟨by omega, rfl, by omega, by omega⟩))


/-! ### channel order and crossing searches -/

theorem valid_bund (ι : ℕ) (hv : F.valid ι) : F.bund ι < F.DD (F.chC ι) := by
  have := hv.2; unfold bund; split_ifs <;> omega

theorem rungCh_owner_rng' (ι : ℕ) (hv : F.valid ι) : F.rungCh (F.owner ι) (F.rng ι) = ι := by
  have hb := F.valid_bund ι hv
  obtain ⟨ho, hc, hcnt⟩ := F.owner_spec ι hb
  have h2 := hv.2
  unfold rungCh; rw [hc, hcnt]
  have key : rpos (F.bund ι) (F.DD (F.chC ι)) (F.rng ι) = F.chP ι := by
    unfold rpos bund rng; split_ifs <;> omega
  rw [key]; unfold chC chP; exact Nat.div_add_mod' ι F.WW

theorem Xch_lt_iff (ι1 ι2 : ℕ) (h1 : F.valid ι1) (h2 : F.valid ι2) : F.Xch ι1 < F.Xch ι2 ↔ ι1 < ι2 := by
  constructor
  · intro h
    rcases lt_trichotomy ι1 ι2 with h3 | h3 | h3
    · exact h3
    · subst h3; omega
    · have := F.Xch_lt ι2 ι1 h2 h1 h3; omega
  · intro h; have := F.Xch_lt ι1 ι2 h1 h2 h; omega

theorem prevX_eq (q a ι' : ℕ) (hc' : F.crossesB q ι' = true) (h1 : F.Xch ι' < a)
    (h2 : ∀ ι'', F.crossesB q ι'' = true → F.Xch ι'' < a → ι'' ≤ ι') : F.prevX q a = some ι' := by
  unfold prevX
  rw [(maxBelow_spec _ _ _).2 ⟨(F.crosses_lt q ι' hc').2, by simp [hc', h1], fun x hx1 hx2 => ?_⟩]
  rcases hcx : F.crossesB q x
  · simp
  · simp only [Bool.true_and, decide_eq_false_iff_not, not_lt]
    by_contra hh; push Not at hh; have := h2 x hcx hh; omega

theorem prevX_none (q a : ℕ) (h : ∀ ι'', F.crossesB q ι'' = true → a ≤ F.Xch ι'') : F.prevX q a = none := by
  unfold prevX
  rw [(maxBelow_none _ _).2 (fun x _ => ?_)]
  rcases hcx : F.crossesB q x
  · simp
  · have := h x hcx; simp; omega

theorem nextX_eq (q a ι : ℕ) (hc : F.crossesB q ι = true) (h1 : a < F.Xch ι)
    (h2 : ∀ ι'', ι'' < ι → F.crossesB q ι'' = true → F.Xch ι'' ≤ a) : F.nextX q a = some ι := by
  unfold nextX
  rw [(minIn_spec _ _ _ _).2 ⟨Nat.zero_le _, (F.crosses_lt q ι hc).2, by simp [hc, h1], fun x _ hx2 => ?_⟩]
  rcases hcx : F.crossesB q x
  · simp
  · have := h2 x hx2 hcx; simp; omega

theorem nextX_none (q a : ℕ) (h : ∀ ι'', F.crossesB q ι'' = true → F.Xch ι'' ≤ a) : F.nextX q a = none := by
  unfold nextX
  rw [(minIn_none _ _ _).2 (fun x _ _ => ?_)]
  rcases hcx : F.crossesB q x
  · simp
  · have := h x hcx; simp; omega

theorem crossAbove_eq (ι y q2 : ℕ) (hc : F.crossesB q2 ι = true) (h1 : ay q2 + 3 ≤ y)
    (h2 : ∀ q3, q2 < q3 → F.crossesB q3 ι = true → y < ay q3 + 3) : F.crossAbove ι y = some q2 := by
  unfold crossAbove
  rw [(maxBelow_spec _ _ _).2 ⟨(F.crosses_lt q2 ι hc).1, by simp [hc, h1], fun x hx1 _ => ?_⟩]
  rcases hcx : F.crossesB x ι
  · simp
  · have := h2 x hx1 hcx; simp; omega

theorem crossAbove_none (ι y : ℕ) (h : ∀ q3, F.crossesB q3 ι = true → y < ay q3 + 3) :
    F.crossAbove ι y = none := by
  unfold crossAbove
  rw [(maxBelow_none _ _).2 (fun x _ => ?_)]
  rcases hcx : F.crossesB x ι
  · simp
  · have := h x hcx; simp; omega

/-- a channel not threaded by line `q'` but started above it lies to the right of all of `q'`'s rungs -/
theorem vert_right (q' ι r : ℕ) (hq' : q' < F.NN) (hv : F.valid ι) (hcr : F.crossesB q' ι = false)
    (hr : r < 4) (hown : F.owner ι < q' ∨ (F.owner ι = q' ∧ r < F.rng ι)) :
    F.Xch (F.rungCh q' r) < F.Xch ι := by
  have hb := F.valid_bund ι hv
  obtain ⟨ho, hcol, hcnt⟩ := F.owner_spec ι hb
  have hvr := F.rungCh_valid q' r hq' hr
  have ht := F.rank_lt_DD q' hq'
  rcases hown with hlt | ⟨heq, hrr⟩
  · have hbl := (F.owner_lt_iff ι q' hb).1 hlt
    have hii : ι < F.II := by
      have := F.chC_chP ι; have := hv.1; have := F.valid_WW ι hv
      unfold II
      have := Nat.mul_le_mul_right F.WW (show F.chC ι + 1 ≤ F.CC by omega); rw [Nat.add_mul] at this; omega
    have hnc : ¬ (F.chC ι < F.col q' ∨ (F.chC ι = F.col q' ∧ F.rng ι < 2)) := by
      intro hh
      have : F.crossesB q' ι = true := (F.crossesB_iff q' ι).2 ⟨hq', hii, hv.2, hbl, hh⟩
      rw [hcr] at this; exact absurd this (by simp)
    push Not at hnc
    rcases Nat.lt_or_ge (F.col q') (F.chC ι) with hc | hc
    · have h1 := (F.Xch_bounds _ hvr).2
      have h2 := (F.Xch_bounds _ hv).1
      have h3 := F.Xc_le _ _ hc
      rw [F.rungCh_chC q' r hq' hr] at h1
      omega
    · have hce : F.chC ι = F.col q' := by omega
      have hr2 := hnc.2 hce
      have hp := F.rungCh_chP q' r hq' hr
      have hX1 : F.Xch (F.rungCh q' r) = F.Xc (F.col q') + 8 * F.chP (F.rungCh q' r) + 4 := by
        unfold Xch; rw [F.rungCh_chC q' r hq' hr]
      have hX2 : F.Xch ι = F.Xc (F.col q') + 8 * F.chP ι + 4 := by unfold Xch; rw [hce]
      rw [hX1, hX2, hp]
      have h4 := hv.2
      rw [hce] at hbl h4
      unfold bund at hbl; unfold rng at hr2
      rw [hce] at hbl hr2
      unfold rpos
      split_ifs at hbl hr2 <;> split_ifs <;> omega
  · have e := F.rungCh_owner_rng' ι hv
    rw [heq] at e
    have hrl := F.rng_lt ι
    conv_rhs => rw [← e]
    rw [F.Xch_lt_iff _ _ hvr (by rw [e]; exact hv)]
    unfold rungCh
    have h1 := rpos_lt _ _ r ht hr
    have h2 := rpos_lt _ _ (F.rng ι) ht hrl
    have : rpos (F.cnt (F.col q') q') (F.DD (F.col q')) r < rpos (F.cnt (F.col q') q') (F.DD (F.col q')) (F.rng ι) := by
      unfold rpos; split_ifs <;> omega
    omega


/-! ### the line region -/

theorem own_regLine (a b : ℕ) (hb1 : 3 ≤ b) (hb2 : b < F.Yb) (ha1 : XS < a) (ha2 : a < F.XR) :
    F.own (a, b) = F.lineDec a b := by
  have hZ := F.Zb_eq
  have hYb : F.Yb = 3 + 6 * F.NN := rfl
  unfold own; dsimp only
  rw [if_neg (by rw [YTop_eq]; omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem nextC_cases (q ι : ℕ) :
    (∃ q3, q < q3 ∧ q3 < F.NN ∧ F.crossesB q3 ι = true ∧ (∀ x, q < x → x < q3 → F.crossesB x ι = false) ∧
      F.yEnd q ι = ay q3) ∨ ((∀ x, q < x → F.crossesB x ι = false) ∧ F.yEnd q ι = F.Yb - 1) := by
  rcases h : F.nextC q ι with _ | q3
  · right
    have := (minIn_none _ _ _).1 h
    refine ⟨fun x hx => ?_, by unfold yEnd; rw [h]⟩
    by_cases hxN : x < F.NN
    · exact this x (by omega) hxN
    · rcases hcx : F.crossesB x ι
      · rfl
      · exact absurd (F.crosses_lt x ι hcx).1 hxN
  · left
    obtain ⟨h1, h2, h3, h4⟩ := (minIn_spec _ _ _ _).1 h
    exact ⟨q3, by omega, h2, h3, fun x hx1 hx2 => h4 x (by omega) hx2, by unfold yEnd; rw [h]⟩

theorem yEnd_le_cross (q ι q3 : ℕ) (hq3 : q < q3) (hc : F.crossesB q3 ι = true) : F.yEnd q ι ≤ ay q3 := by
  rcases F.nextC_cases q ι with ⟨q4, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · rw [h5]; by_contra hh
    have : q3 < q4 := by simp only [ay_eq] at hh; omega
    rw [h4 q3 hq3 this] at hc; exact absurd hc (by simp)
  · rw [h1 q3 hq3] at hc; exact absurd hc (by simp)

theorem prevC_of_yEnd (q ι q3 : ℕ) (hc : F.crossesB q ι = true) (hq3 : q < q3) (hc3 : F.crossesB q3 ι = true)
    (he : F.yEnd q ι = ay q3) : F.prevC q3 ι = some q := by
  have hq3N := (F.crosses_lt q3 ι hc3).1
  rcases F.nextC_cases q ι with ⟨q4, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · rw [h5] at he; simp only [ay_eq] at he
    have : q4 = q3 := by omega
    subst this
    exact (F.prevC_spec _ _ _).2 ⟨hq3, hc, h4⟩
  · rw [h2] at he; simp only [Yb, ay_eq] at he; omega

theorem prevC_none_of_yEnd (o ι q3 : ℕ) (hv : F.valid ι) (ho : F.owner ι = o) (hq3 : o < q3)
    (hc3 : F.crossesB q3 ι = true) (he : F.yEnd o ι = ay q3) : F.prevC q3 ι = none := by
  rcases F.nextC_cases o ι with ⟨q4, h1, h2, h3, h4, h5⟩ | ⟨h1, h2⟩
  · rw [h5] at he; simp only [ay_eq] at he
    have : q4 = q3 := by omega
    subst this
    refine (F.prevC_none _ _).2 (fun x hx => ?_)
    rcases hcx : F.crossesB x ι
    · rfl
    · have := F.crosses_owner_lt x ι hcx
      rw [h4 x (by omega) hx] at hcx; exact absurd hcx (by simp)
  · rw [h1 q3 hq3] at hc3; exact absurd hc3 (by simp)

theorem Xch_lt_XR (ι : ℕ) (hv : F.valid ι) : F.Xch ι < F.XR ∧ 14 ≤ F.Xch ι := by
  have hb := F.Xch_bounds ι hv
  have := F.Lc_le_XR (F.chC ι) hv.1
  have := F.Xc_ge (F.chC ι)
  unfold Lc at *; omega

theorem own_R (q ι : ℕ) (hc : F.crossesB q ι = true) (pt : ℕ × ℕ) (h : pt ∈ F.wlist (6, q, ι, 0)) :
    F.own pt = vR q ι := by
  have hq := (F.crosses_lt q ι hc).1
  have hv := F.crosses_valid q ι hc
  have ho := F.crosses_owner_lt q ι hc
  have hyE := F.yEnd_ge q ι hq
  have hyL := F.yEnd_le q ι
  have hYb : F.Yb = 3 + 6 * F.NN := rfl
  have hX := F.Xch_lt_XR ι hv
  have hXS := XS_eq
  obtain ⟨a, y⟩ := pt
  have hpt : a = F.Xch ι ∧ ay q + 3 ≤ y ∧ y ≤ F.yEnd q ι := by
    simp only [wlist] at h
    split_ifs at h
    · rw [mem_vF] at h; simp only at h; omega
    · rw [mem_vB _ _ _ (by omega)] at h; simp only at h; omega
  obtain ⟨rfl, h1, h2⟩ := hpt
  simp only [ay_eq] at h1 hyE
  rw [F.own_regLine _ _ (by omega) (by omega) (by omega) hX.1]
  unfold lineDec; dsimp only
  have hq'N : (y - 3) / 6 < F.NN := by omega
  by_cases hbr : (y - 3) % 6 ≤ 3 ∧ F.Xch ι ≤ F.Xch (F.rungCh ((y - 3) / 6) (3 - (y - 3) % 6))
  · rw [if_pos hbr, F.chanAt_Xch ι hv]; dsimp only
    rcases hcq : F.crossesB ((y - 3) / 6) ι
    · exfalso
      have := F.vert_right ((y - 3) / 6) ι (3 - (y - 3) % 6) hq'N hv hcq (by omega) (Or.inl (by omega))
      omega
    · rw [if_pos rfl]
      by_cases hqq : (y - 3) / 6 = q
      · rw [if_neg (by omega), if_pos (by omega), hqq]
      · have hgt : q < (y - 3) / 6 := by omega
        have hle := F.yEnd_le_cross q ι _ hgt hcq
        simp only [ay_eq] at hle
        rw [if_pos (by omega)]
        unfold above
        rw [F.prevC_of_yEnd q ι _ hc hgt hcq (by simp only [ay_eq]; omega)]
  · rw [if_neg hbr]
    unfold vertDec
    rw [F.chanAt_Xch ι hv]; dsimp only
    rw [F.crossAbove_eq ι y q hc (by simp only [ay_eq]; omega) (fun q3 hq3 hc3 => by
      have := F.yEnd_le_cross q ι q3 hq3 hc3; simp only [ay_eq] at this ⊢; omega)]


theorem rowx_fin (o k : ℕ) : F.rowx o 0 k = ay o + 3 - (k - 1) := by
  unfold rowx startDown
  rcases hs : F.lstart o 0 with _ | ι'
  · simp
  · have hl : F.lastX o F.II = some ι' := by simpa [lstart, kappaIdx] using hs
    have hc' := ((F.lastX_spec o _ ι').1 hl).2.1
    have hd := F.up_of_chP ι' (F.crosses_valid o ι' hc') (F.cross_last o ι' hl)
    simp [hd]

theorem own_cornerV (o k y : ℕ) (hq : o < F.NN) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (h1 : ay o + 3 - (k - 1) + 1 ≤ y) (h2 : y ≤ F.yEnd o (F.rungCh o (k - 1))) :
    F.own (F.Xch (F.rungCh o (k - 1)), y) = vL o 0 (k - 1) := by
  set ι := F.rungCh o (k - 1) with hι
  have hv := F.rungCh_valid o (k - 1) hq (by omega)
  have hown : F.owner ι = o := F.rungCh_owner o (k - 1) hq (by omega)
  have hrng : F.rng ι = k - 1 := F.rungCh_rng o (k - 1) hq (by omega)
  have hyL := F.yEnd_le o ι
  have hYb : F.Yb = 3 + 6 * F.NN := rfl
  have hX := F.Xch_lt_XR ι hv
  have hXS := XS_eq
  simp only [ay_eq] at h1
  rw [F.own_regLine _ _ (by omega) (by omega) (by omega) hX.1]
  unfold lineDec; dsimp only
  have hq'N : (y - 3) / 6 < F.NN := by omega
  have hres : vL (F.owner ι) 0 (F.rng ι) = vL o 0 (k - 1) := by rw [hown, hrng]
  by_cases hbr : (y - 3) % 6 ≤ 3 ∧ F.Xch ι ≤ F.Xch (F.rungCh ((y - 3) / 6) (3 - (y - 3) % 6))
  · rw [if_pos hbr, F.chanAt_Xch ι hv]; dsimp only
    rcases hcq : F.crossesB ((y - 3) / 6) ι
    · exfalso
      have := F.vert_right ((y - 3) / 6) ι (3 - (y - 3) % 6) hq'N hv hcq (by omega)
        (by
          by_cases hqo : (y - 3) / 6 = o
          · right; refine ⟨hown.trans hqo.symm, ?_⟩; rw [hrng]; omega
          · left; rw [hown]; omega)
      omega
    · rw [if_pos rfl]
      have hgt : o < (y - 3) / 6 := by
        have := F.crosses_owner_lt _ ι hcq; rw [hown] at this; exact this
      have hle := F.yEnd_le_cross o ι _ hgt hcq
      simp only [ay_eq] at hle
      rw [if_pos (by omega)]
      unfold above
      rw [F.prevC_none_of_yEnd o ι _ hv hown hgt hcq (by simp only [ay_eq]; omega)]
      exact hres
  · rw [if_neg hbr]
    unfold vertDec
    rw [F.chanAt_Xch ι hv]; dsimp only
    rw [F.crossAbove_none ι y (fun q3 hc3 => by
      have hgt := F.crosses_owner_lt q3 ι hc3
      rw [hown] at hgt
      have := F.yEnd_le_cross o ι q3 hgt hc3; simp only [ay_eq] at this ⊢; omega)]
    exact hres


/-- ladder decoding on the rows of line `o` right of its last crossing -/
theorem ladDec_fin (o r a : ℕ) (hq : o < F.NN) (hr : r ≤ 3)
    (hpos : ∀ ι', F.lastX o F.II = some ι' → F.Xch ι' < a) :
    F.ladDec o r a = vL o 0 (if F.lastX o F.II = none ∧ a = XS + 1 ∧ r = 2 then 0
      else if F.lastX o F.II = none ∧ a = XS + 1 ∧ r = 1 then 3 else 3 - r) := by
  unfold ladDec; dsimp only
  rcases hl : F.lastX o F.II with _ | ι'
  · have hno := (F.lastX_none o F.II).1 hl
    have hnc : ∀ ι'', F.crossesB o ι'' = false := fun ι'' => by
      rcases hcx : F.crossesB o ι''
      · rfl
      · have := (F.crosses_lt o ι'' hcx).2; rw [hno ι'' this] at hcx; exact hcx.symm
    rw [F.prevX_none o a (fun ι'' h => by rw [hnc ι''] at h; exact absurd h (by simp)),
      F.nextX_none o a (fun ι'' h => by rw [hnc ι''] at h; exact absurd h (by simp))]
    simp only [Option.isNone_none, true_and, Bool.false_eq_true, if_false]
    congr 2; split_ifs <;> omega
  · obtain ⟨hlt, hc', hno⟩ := (F.lastX_spec o _ ι').1 hl
    have hd := F.up_of_chP ι' (F.crosses_valid o ι' hc') (F.cross_last o ι' hl)
    have hv' := F.crosses_valid o ι' hc'
    have hp := hpos ι' hl
    have hle : ∀ ι'', F.crossesB o ι'' = true → ι'' ≤ ι' := fun ι'' h => by
      by_contra hh; push Not at hh
      rw [hno ι'' hh (F.crosses_lt o ι'' h).2] at h; exact absurd h (by simp)
    have hXle : ∀ ι'', F.crossesB o ι'' = true → F.Xch ι'' ≤ F.Xch ι' := fun ι'' h => by
      rcases Nat.lt_or_eq_of_le (hle ι'' h) with h2 | h2
      · have := F.Xch_lt _ _ (F.crosses_valid o ι'' h) hv' h2; omega
      · rw [h2]
    rw [F.prevX_eq o a ι' hc' hp (fun ι'' h _ => hle ι'' h),
      F.nextX_none o a (fun ι'' h => by have := hXle ι'' h; omega)]
    simp only [Option.isNone_some, Bool.false_eq_true, false_and, if_false, hd, reduceCtorEq]
    rw [show 4 - r - 1 = 3 - r by omega]

theorem own_cornerH (o k a b : ℕ) (hq : o < F.NN) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (h : (a, b) ∈ F.cornerPre o k ++ hF (F.cornerXs o k) (F.rowx o 0 k)
      (F.Xch (F.rungCh o (k - 1)) - F.cornerXs o k + 1)) :
    F.own (a, b) = vL o 0 (k - 1) := by
  have hv := F.rungCh_valid o (k - 1) hq (by omega)
  have hX := F.Xch_lt_XR _ hv
  have hYb : F.Yb = 3 + 6 * F.NN := rfl
  have hXS := XS_eq
  have hrow := F.rowx_fin o k
  have hay : ay o = 3 + 6 * o := rfl
  have hturn : ∀ r, r ≤ 3 → 14 ≤ F.Xch (F.rungCh o r) := fun r hr =>
    (F.Xch_lt_XR _ (F.rungCh_valid o r hq (by omega))).2
  -- the abscissa range and the row
  have key : XS < a ∧ a ≤ F.Xch (F.rungCh o (k - 1)) ∧ 3 ≤ b ∧ b < F.Yb ∧ (b - 3) / 6 = o ∧
      (((b - 3) % 6 = 4 - k ∧ (F.lastX o F.II = none → a = XS + 1 → k = 1 ∨ k = 4)) ∨
        (F.lastX o F.II = none ∧ a = XS + 1 ∧
        ((k = 1 ∧ (b - 3) % 6 = 2) ∨ (k = 4 ∧ (b - 3) % 6 = 1)))) ∧
      (∀ ι', F.lastX o F.II = some ι' → F.Xch ι' < a) := by
    unfold cornerPre cornerXs at h
    have hls : F.lstart o 0 = F.lastX o F.II := by simp [lstart, kappaIdx]
    rw [hls] at h
    rcases hl : F.lastX o F.II with _ | ι'
    · rw [hl] at h; simp only at h
      rw [List.mem_append, mem_hF] at h
      simp only [ay_eq] at hrow
      interval_cases k <;> simp only [↓reduceIte, Nat.reduceEqDiff, true_or, or_true, or_self,
        List.mem_singleton, List.not_mem_nil, false_or, Prod.mk.injEq] at h
      · rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
        · exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, by omega⟩⟩,
            fun _ h => by simp at h⟩
        · exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inl ⟨by omega, fun _ _ => by omega⟩, fun _ h => by simp at h⟩
      · obtain ⟨h1, h2, h3⟩ := h
        exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inl ⟨by omega, fun _ _ => by omega⟩, fun _ h => by simp at h⟩
      · obtain ⟨h1, h2, h3⟩ := h
        exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inl ⟨by omega, fun _ _ => by omega⟩, fun _ h => by simp at h⟩
      · rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩
        · exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inr ⟨rfl, rfl, Or.inr ⟨rfl, by omega⟩⟩,
            fun _ h => by simp at h⟩
        · exact ⟨by omega, by omega, by omega, by omega, by omega, Or.inl ⟨by omega, fun _ _ => by omega⟩, fun _ h => by simp at h⟩
    · rw [hl] at h; simp only [List.nil_append, mem_hF, List.mem_append, List.not_mem_nil, false_or] at h
      obtain ⟨h1, h2, h3⟩ := h; try simp only at h1 h2 h3
      simp only [ay_eq] at hrow
      have hc' := ((F.lastX_spec o _ ι').1 hl).2.1
      have hv' := F.crosses_valid o ι' hc'
      have := (F.Xch_lt_XR ι' hv').2
      have := F.Xch_lt ι' _ hv' hv (F.crosses_lt_rung o ι' (k - 1) hq (by omega) hc')
      refine ⟨by omega, by omega, by omega, by omega, by omega, Or.inl ⟨by omega, fun h => by simp at h⟩, fun ι'' hh => ?_⟩
      have e : ι' = ι'' := Option.some.inj hh
      subst e; omega
  obtain ⟨ha1, ha2, hb1, hb2, hqo, hr, hpos⟩ := key
  rw [F.own_regLine _ _ hb1 hb2 ha1 (by omega)]
  unfold lineDec; dsimp only
  have hr3 : (b - 3) % 6 ≤ 3 := by omega
  have hle : a ≤ F.Xch (F.rungCh o (3 - (b - 3) % 6)) := by
    rcases hr with ⟨hr, -⟩ | ⟨-, ha, (⟨-, hr⟩ | ⟨-, hr⟩)⟩
    · rw [show 3 - (b - 3) % 6 = k - 1 by omega]; exact ha2
    · have := hturn (3 - (b - 3) % 6) (by omega); omega
    · have := hturn (3 - (b - 3) % 6) (by omega); omega
  rw [if_pos ⟨hr3, by rw [hqo]; exact hle⟩, hqo]
  have hlad : F.ladDec o ((b - 3) % 6) a = vL o 0 (k - 1) := by
    rw [F.ladDec_fin o _ a hq hr3 hpos]
    congr 1
    rcases hr with ⟨hr, hsl⟩ | ⟨hl, ha, (⟨hk, hr⟩ | ⟨hk, hr⟩)⟩
    · split_ifs with h1 h2
      · have := hsl h1.1 h1.2.1; omega
      · have := hsl h2.1 h2.2.1; omega
      · omega
    · rw [if_pos ⟨hl, ha, hr⟩]; omega
    · rw [if_neg (by omega), if_pos ⟨hl, ha, hr⟩]; omega
  rcases hch : F.chanAt a with _ | ι''
  · exact hlad
  · dsimp only
    rcases hcx : F.crossesB o ι''
    · rw [if_neg (by simp)]; exact hlad
    · exfalso
      obtain ⟨hv'', hX''⟩ := F.chanAt_some a ι'' hch
      rcases hl : F.lastX o F.II with _ | ι'
      · have := (F.lastX_none o F.II).1 hl ι'' (F.crosses_lt o ι'' hcx).2
        rw [this] at hcx; exact absurd hcx (by simp)
      · obtain ⟨hlt, hc', hno⟩ := (F.lastX_spec o _ ι').1 hl
        have hp := hpos ι' hl
        have hle2 : ι'' ≤ ι' := by
          by_contra hh; push Not at hh
          rw [hno ι'' hh (F.crosses_lt o ι'' hcx).2] at hcx; exact absurd hcx (by simp)
        rcases Nat.lt_or_eq_of_le hle2 with h2 | h2
        · have := F.Xch_lt _ _ hv'' (F.crosses_valid o ι' hc') h2; omega
        · subst h2; omega


theorem own_corner (o x : ℕ) (hq : o < F.NN) (hx : x < 4) (pt : ℕ × ℕ) (h : pt ∈ F.wlist (5, o, 0, x)) :
    F.own pt = vL o 0 x := by
  have hmem : pt ∈ F.cornerList o (x + 1) := by
    simp only [wlist, if_true, show x < 4 from hx, if_true] at h
    split_ifs at h
    · exact List.mem_reverse.1 h
    · exact h
  obtain ⟨a, b⟩ := pt
  have hrow := F.rowx_fin o (x + 1)
  unfold cornerList at hmem
  rw [List.mem_append] at hmem
  rcases hmem with hh | hv
  · have := F.own_cornerH o (x + 1) a b hq (by omega) (by omega) hh
    simpa using this
  · rw [mem_vF] at hv
    obtain ⟨rfl, h1, h2⟩ := hv
    have := F.own_cornerV o (x + 1) b hq (by omega) (by omega) (by rw [← hrow]; omega) (by omega)
    simpa using this


def segIdx (q ι r a : ℕ) : ℕ :=
  match F.lastX q ι with
  | none => if a = XS + 1 ∧ r = 2 then 0 else if a = XS + 1 ∧ r = 1 then 3 else
      (if (4 - r) % 2 = 1 then (if a + 4 ≤ F.Xch ι then 4 - r - 1 else 4 - r + 3)
       else (if (if 4 - r = 2 then XS + 5 else XS + 3) ≤ a then 4 - r + 3 else 4 - r - 1))
  | some ι' =>
      let k := if F.down ι' then r + 1 else 4 - r
      if k % 2 = 1 then (if a + 4 ≤ F.Xch ι then k - 1 else k + 3)
      else (if F.Xch ι' + 4 ≤ a then k + 3 else k - 1)

theorem own_seg_gen (q ι r a : ℕ) (hc : F.crossesB q ι = true) (hr : r ≤ 3) (hlo : XS < a)
    (hp : ∀ ι', F.lastX q ι = some ι' → F.Xch ι' < a) (hhi : a < F.Xch ι) :
    F.own (a, ay q + r) = vL q (ι + 1) (F.segIdx q ι r a) := by
  have hq := (F.crosses_lt q ι hc).1
  have hv := F.crosses_valid q ι hc
  have hX := F.Xch_lt_XR ι hv
  have hYb : F.Yb = 3 + 6 * F.NN := rfl
  have hay : ay q = 3 + 6 * q := rfl
  have hturn : a ≤ F.Xch (F.rungCh q (3 - r)) := by
    have := F.Xch_lt ι _ hv (F.rungCh_valid q (3 - r) hq (by omega)) (F.crosses_lt_rung q ι (3 - r) hq (by omega) hc)
    omega
  rw [F.own_regLine _ _ (by omega) (by omega) hlo (by omega)]
  unfold lineDec; dsimp only
  have e1 : (ay q + r - 3) / 6 = q := by omega
  have e2 : (ay q + r - 3) % 6 = r := by omega
  rw [e1, e2, if_pos ⟨hr, hturn⟩]
  -- crossings of `q` left of `ι` are at most `lastX q ι`
  have hlad : F.ladDec q r a = vL q (ι + 1) (F.segIdx q ι r a) := by
    unfold ladDec segIdx; dsimp only
    rcases hl : F.lastX q ι with _ | ι'
    · have hno := (F.lastX_none q ι).1 hl
      rw [F.prevX_none q a (fun ι'' h => by
          rcases Nat.lt_or_ge ι'' ι with h2 | h2
          · rw [hno ι'' h2] at h; exact absurd h (by simp)
          · rcases Nat.lt_or_eq_of_le h2 with h3 | h3
            · have := F.Xch_lt _ _ hv (F.crosses_valid q ι'' h) h3; omega
            · subst h3; omega),
        F.nextX_eq q a ι hc hhi (fun ι'' h2 h => by rw [hno ι'' h2] at h; exact absurd h (by simp))]
      simp only [Option.isNone_none, true_and, Bool.false_eq_true, if_false, ↓reduceIte]
    · obtain ⟨hlt, hc', hno⟩ := (F.lastX_spec q ι ι').1 hl
      have hv' := F.crosses_valid q ι' hc'
      have hpa := hp ι' hl
      rw [F.prevX_eq q a ι' hc' hpa (fun ι'' h h2 => by
          by_contra hh; push Not at hh
          rcases Nat.lt_or_ge ι'' ι with h3 | h3
          · rw [hno ι'' hh h3] at h; exact absurd h (by simp)
          · rcases Nat.lt_or_eq_of_le h3 with h4 | h4
            · have := F.Xch_lt _ _ hv (F.crosses_valid q ι'' h) h4; omega
            · subst h4; omega),
        F.nextX_eq q a ι hc hhi (fun ι'' h2 h => by
          have : ι'' ≤ ι' := by
            by_contra hh; push Not at hh; rw [hno ι'' hh h2] at h; exact absurd h (by simp)
          rcases Nat.lt_or_eq_of_le this with h4 | h4
          · have := F.Xch_lt _ _ (F.crosses_valid q ι'' h) hv' h4; omega
          · subst h4; omega)]
      simp only [Option.isNone_some, Bool.false_eq_true, false_and, if_false]
  rcases hch : F.chanAt a with _ | ι''
  · exact hlad
  · dsimp only
    rcases hcx : F.crossesB q ι''
    · rw [if_neg (by simp)]; exact hlad
    · exfalso
      obtain ⟨hv'', hX''⟩ := F.chanAt_some a ι'' hch
      have hlt : ι'' < ι := (F.Xch_lt_iff _ _ hv'' hv).1 (by omega)
      rcases hl : F.lastX q ι with _ | ι'
      · rw [(F.lastX_none q ι).1 hl ι'' hlt] at hcx; exact absurd hcx (by simp)
      · obtain ⟨hlt', hc', hno⟩ := (F.lastX_spec q ι ι').1 hl
        have hpa := hp ι' hl
        rcases Nat.lt_trichotomy ι'' ι' with h3 | h3 | h3
        · have := F.Xch_lt _ _ hv'' (F.crosses_valid q ι' hc') h3; omega
        · subst h3; omega
        · rw [hno ι'' h3 hlt] at hcx; exact absurd hcx (by simp)


theorem own_seg (q ι x : ℕ) (hc : F.crossesB q ι = true) (hx : x < 8) (pt : ℕ × ℕ)
    (h : pt ∈ F.wlist (5, q, ι + 1, x)) : F.own pt = vL q (ι + 1) x := by
  obtain ⟨hb1, hb2⟩ := F.seg_bounds q ι hc
  have hXS := XS_eq
  have hay : ay q = 3 + 6 * q := rfl
  obtain ⟨a, b⟩ := pt
  simp only [wlist, show ι + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel] at h
  unfold rowx startDown startX at h
  rw [F.lstart_seg] at h
  rcases hl : F.lastX q ι with _ | ι'
  · rw [hl] at h
    simp only [Option.isNone_none, if_true, Bool.false_eq_true, if_false] at h
    have hp : ∀ ι', F.lastX q ι = some ι' → F.Xch ι' < a := fun ι' h => by rw [hl] at h; simp at h
    interval_cases x <;>
      simp (disch := omega) only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceAdd, true_or,
        or_true, or_false, false_or, OfNat.ofNat_ne_zero, one_ne_zero, List.mem_append, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, mem_hF, mem_hB, Prod.mk.injEq] at h <;>
      (rw [show b = ay q + (b - ay q) by omega,
        F.own_seg_gen q ι (b - ay q) a hc (by omega) (by omega) hp (by omega)]
       congr 1; unfold segIdx; rw [hl]; dsimp only; split_ifs <;> omega)
  · rw [hl] at h
    have h8 := hb2 ι' (by rw [F.lstart_seg]; exact hl)
    have h14 := (F.Xch_lt_XR ι' (F.crosses_valid q ι' ((F.lastX_spec q ι ι').1 hl).2.1)).2
    simp only [Option.isNone_some, Bool.false_eq_true, if_false] at h
    rcases hd : F.down ι' <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at h <;>
    interval_cases x <;>
      simp (disch := omega) only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceAdd, true_or,
        or_true, or_false, false_or, OfNat.ofNat_ne_zero, one_ne_zero, List.mem_append, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, mem_hF, mem_hB, Prod.mk.injEq] at h <;>
      (rw [show b = ay q + (b - ay q) by omega,
        F.own_seg_gen q ι (b - ay q) a hc (by omega) (by omega)
          (fun ι'' h' => by rw [hl] at h'; cases h'; omega) (by omega)]
       congr 1; unfold segIdx; rw [hl]; dsimp only; simp only [hd, ↓reduceIte, Bool.false_eq_true]; split_ifs <;> omega)


/-! ### the decoder is correct on every present wire -/

theorem own_correct (v : Code) (hv : F.presV F.NN 0 v) (pt : ℕ × ℕ) (h : pt ∈ F.wlist v) : F.own pt = v := by
  obtain ⟨k, a, b, x⟩ := v
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | omega | (simp [presV] at hv)
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨ha, rfl, rfl⟩ := hv; exact F.own_vc a ha pt h
  · obtain ⟨ha, rfl, rfl⟩ := hv
    rcases Nat.lt_or_eq_of_le ha with ha | rfl
    · exact F.own_sv a ha pt h
    · exact F.own_svN pt h
  · obtain ⟨ha, hb, rfl⟩ := hv; exact F.own_dv a b ha hb pt h
  · obtain ⟨ha, hb, rfl⟩ := hv; exact F.own_ev a b ha hb pt h
  · obtain ⟨ha, rfl, hx⟩ := hv; exact F.own_P a x ha hx pt h
  · obtain ⟨hx, hl⟩ := hv
    rcases hl with ⟨rfl, ha, -⟩ | ⟨hb1, hc, -⟩
    · by_cases hx4 : x < 4
      · exact F.own_corner a x ha hx4 pt h
      · exact F.own_fun a x ha (by omega) hx pt h
    · obtain ⟨ι, rfl⟩ : ∃ ι, b = ι + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hc
      exact F.own_seg a ι x hc hx pt h
  · obtain ⟨rfl, hc, -⟩ := hv; exact F.own_R a b hc pt h

/-- distinct present wires use disjoint sets of grid points -/
theorem wires_disjoint (v w : Code) (hv : F.presV F.NN 0 v) (hw : F.presV F.NN 0 w) (pt : ℕ × ℕ)
    (h1 : pt ∈ F.wlist v) (h2 : pt ∈ F.wlist w) : v = w := by
  rw [← F.own_correct v hv pt h1, F.own_correct w hw pt h2]

end PCNF
end PlanarHC

-- ===== Split =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PlanarHC
open SimpleGraph Classical

variable {V : Type} [Fintype V] (A : V → V → Prop)

/-- The vertex-split graph of a digraph: `v` becomes the path `(v,0) - (v,1) - (v,2)` and an arc
`u → w` becomes the edge `(u,2) - (w,0)`. -/
def splitRel (p q : V × Fin 3) : Prop :=
  (p.1 = q.1 ∧ ((p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 2))) ∨ (p.2 = 2 ∧ q.2 = 0 ∧ A p.1 q.1)

def splitG : SimpleGraph (V × Fin 3) := SimpleGraph.fromRel (splitRel A)

/-- A directed Hamiltonian cycle, as a successor permutation with a single orbit. -/
def DHC : Prop := ∃ σ : Equiv.Perm V, (∀ v, A v (σ v)) ∧ ∀ v w, ∃ k : ℕ, (σ ^ k) v = w

theorem splitG_adj (p q : V × Fin 3) : (splitG A).Adj p q ↔
    (p.1 = q.1 ∧ ((p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 0) ∨ (p.2 = 1 ∧ q.2 = 2) ∨
      (p.2 = 2 ∧ q.2 = 1))) ∨ (p.2 = 2 ∧ q.2 = 0 ∧ A p.1 q.1) ∨ (p.2 = 0 ∧ q.2 = 2 ∧ A q.1 p.1) := by
  obtain ⟨a, i⟩ := p; obtain ⟨b, j⟩ := q
  simp only [splitG, fromRel_adj, splitRel, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, h | h⟩
    · rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, h⟩ <;> simp_all
    · rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl, h⟩ <;> simp_all
  · rintro (⟨rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
    · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · refine ⟨by simp, Or.inl (Or.inr ⟨rfl, rfl, h⟩)⟩
    · refine ⟨by simp, Or.inr (Or.inr ⟨rfl, rfl, h⟩)⟩


theorem ham_of_cycle' {W : Type} [DecidableEq W] {G : SimpleGraph W} {a : W} (p : G.Walk a a)
    (hc : p.IsCycle) (hs : ∀ v, v ∈ p.support) : p.IsHamiltonianCycle := by
  refine ⟨hc, hc.isPath_tail.isHamiltonian_of_mem fun v => ?_⟩
  rw [SimpleGraph.Walk.support_tail_of_not_nil p hc.not_nil]
  have := hs v
  rw [← SimpleGraph.Walk.cons_tail_support] at this
  rcases List.mem_cons.1 this with rfl | h
  · rw [← SimpleGraph.Walk.support_tail_of_not_nil p hc.not_nil]
    exact SimpleGraph.Walk.end_mem_support _
  · exact h

/-- the cycle subgraph of the split graph determined by a successor permutation -/
def cycG (σ : Equiv.Perm V) : SimpleGraph (V × Fin 3) :=
  SimpleGraph.fromRel (fun p q => (p.1 = q.1 ∧ ((p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 2))) ∨
    (p.2 = 2 ∧ q.2 = 0 ∧ σ p.1 = q.1))

theorem cycG_nbrs (σ : Equiv.Perm V) (x : V) :
    (cycG σ).neighborSet (x, 0) = {(x, 1), (σ.symm x, 2)} ∧
    (cycG σ).neighborSet (x, 1) = {(x, 0), (x, 2)} ∧
    (cycG σ).neighborSet (x, 2) = {(x, 1), (σ x, 0)} := by
  refine ⟨?_, ?_, ?_⟩ <;> ext ⟨y, j⟩ <;>
    simp only [cycG, mem_neighborSet, fromRel_adj, ne_eq, Prod.mk.injEq, Set.mem_insert_iff,
      Set.mem_singleton_iff] <;> fin_cases j <;> simp <;>
    (constructor <;> intro h <;> simp_all [eq_comm])

theorem cycG_le (σ : Equiv.Perm V) (hσ : ∀ v, A v (σ v)) : cycG σ ≤ splitG A := by
  intro p q h
  simp only [cycG, fromRel_adj] at h
  rw [splitG_adj]
  obtain ⟨hne, h | h⟩ := h
  · rcases h with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1, Or.inl ⟨h2, h3⟩⟩
    · exact Or.inl ⟨h1, Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))⟩
    · exact Or.inr (Or.inl ⟨h1, h2, h3 ▸ hσ _⟩)
  · rcases h with ⟨h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, Or.inr (Or.inl ⟨h3, h2⟩)⟩
    · exact Or.inl ⟨h1.symm, Or.inr (Or.inr (Or.inr ⟨h3, h2⟩))⟩
    · exact Or.inr (Or.inr ⟨h2, h1, h3 ▸ hσ _⟩)

theorem cycG_isCycles (σ : Equiv.Perm V) : (cycG σ).IsCycles := by
  rintro ⟨x, j⟩ -
  obtain ⟨h0, h1, h2⟩ := cycG_nbrs σ x
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]; rw [h0, Set.ncard_pair (by simp)]
  · simp only [Fin.mk_one, Fin.isValue]; rw [h1, Set.ncard_pair (by simp)]
  · simp only [Fin.reduceFinMk, Fin.isValue]; rw [h2, Set.ncard_pair (by simp)]

theorem cycG_reach (σ : Equiv.Perm V) (v0 : V) (k : ℕ) (j : Fin 3) :
    (cycG σ).Reachable (v0, 0) ((σ ^ k) v0, j) := by
  have hin : ∀ x : V, ∀ j : Fin 3, (cycG σ).Reachable (x, 0) (x, j) := by
    intro x j
    have a01 : (cycG σ).Adj (x, 0) (x, 1) := by
      rw [← mem_neighborSet, (cycG_nbrs σ x).1]; simp
    have a12 : (cycG σ).Adj (x, 1) (x, 2) := by
      rw [← mem_neighborSet, (cycG_nbrs σ x).2.1]; simp
    fin_cases j
    · exact Reachable.refl _
    · exact a01.reachable
    · exact a01.reachable.trans a12.reachable
  have hstep : ∀ x : V, (cycG σ).Reachable (x, 0) (σ x, 0) := by
    intro x
    have a2 : (cycG σ).Adj (x, 2) (σ x, 0) := by
      rw [← mem_neighborSet, (cycG_nbrs σ x).2.2]; simp
    exact (hin x 2).trans a2.reachable
  induction k generalizing j with
  | zero => simpa using hin v0 j
  | succ k ih =>
    have := (ih 0).trans (hstep ((σ ^ k) v0))
    rw [← Equiv.Perm.mul_apply, ← pow_succ'] at this
    exact this.trans (hin _ j)

theorem ham_of_dhc [Nonempty V] (h : DHC A) :
    ∃ (a : V × Fin 3) (p : (splitG A).Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨σ, hσ, horb⟩ := h
  obtain ⟨v0⟩ := ‹Nonempty V›
  have hcyc := cycG_isCycles σ
  have hne : ((cycG σ).neighborSet (v0, 0)).Nonempty := by
    rw [(cycG_nbrs σ v0).1]; simp
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := (cycG σ).connectedComponentMk (v0, 0)) rfl hne
  refine ⟨(v0, 0), p.mapLe (cycG_le A σ hσ), ?_⟩
  apply ham_of_cycle' _ ((Walk.isCycle_mapLe _).2 hp)
  rintro ⟨x, j⟩
  rw [Walk.support_mapLe_eq_support, ← Walk.mem_verts_toSubgraph, hverts,
    ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  obtain ⟨k, hk⟩ := horb v0 x
  have := cycG_reach σ v0 k j
  rw [hk] at this
  exact this.symm

theorem splitG_nbrs1 (x : V) : (splitG A).neighborSet (x, 1) = {(x, 0), (x, 2)} := by
  ext ⟨y, j⟩
  simp only [mem_neighborSet, splitG_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  fin_cases j <;> simp [eq_comm]

theorem dhc_of_ham [DecidableEq V] {a : V × Fin 3} (p : (splitG A).Walk a a)
    (hp : p.IsHamiltonianCycle) : DHC A := by
  classical
  let H : SimpleGraph (V × Fin 3) := p.toSubgraph.spanningCoe
  have hsupp : ∀ q, q ∈ p.support := fun q => hp.mem_support q
  have hcard : ∀ q, (H.neighborSet q).ncard = 2 := fun q => by
    have := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hsupp q)
    rw [← this]; rfl
  have hle : ∀ q r, H.Adj q r → (splitG A).Adj q r := fun q r h => h.adj_sub
  have hfin : ∀ q, (H.neighborSet q).Finite := fun q => Set.toFinite _
  -- middle vertices
  have hmid : ∀ x, H.neighborSet (x, 1) = {(x, 0), (x, 2)} := by
    intro x
    apply Set.eq_of_subset_of_ncard_le
    · intro r hr; rw [← splitG_nbrs1 A]; exact hle _ _ hr
    · rw [hcard, Set.ncard_pair (by simp)]
    · exact Set.toFinite _
  have h12 : ∀ x, H.Adj (x, 2) (x, 1) := fun x => by
    have : (x, 2) ∈ H.neighborSet (x, 1) := by rw [hmid]; simp
    exact this.symm
  have h01 : ∀ x, H.Adj (x, 0) (x, 1) := fun x => by
    have : (x, 0) ∈ H.neighborSet (x, 1) := by rw [hmid]; simp
    exact this.symm
  -- the other neighbour of an out-vertex
  have hout : ∀ x, ∃ y, A x y ∧ H.Adj (x, 2) (y, 0) := by
    intro x
    obtain ⟨r, hr, hne⟩ := Set.exists_ne_of_one_lt_ncard (s := H.neighborSet (x, 2))
      (by rw [hcard]; omega) (x, 1)
    have := hle _ _ hr
    rw [splitG_adj] at this
    obtain ⟨y, j⟩ := r
    rcases this with ⟨rfl, h⟩ | ⟨-, hj, hA⟩ | ⟨h, -⟩
    · simp at h; simp_all
    · simp at hj; subst hj; exact ⟨y, hA, hr⟩
    · simp at h
  choose σf hσA hσH using hout
  have hinj : Function.Injective σf := by
    intro x x' h
    by_contra hxx
    have hs : ({(σf x, 1), (x, 2), (x', 2)} : Set (V × Fin 3)) ⊆ H.neighborSet (σf x, 0) := by
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · exact h01 _
      · exact (hσH x).symm
      · rw [h]; exact (hσH x').symm
    have := Set.ncard_le_ncard hs (hfin _)
    rw [hcard, Set.ncard_insert_of_notMem (by simp [hxx]), Set.ncard_pair (by simp [hxx])] at this
    omega
  let σ : Equiv.Perm V := Equiv.ofBijective σf hinj.bijective_of_finite
  have hσ : ∀ x, σ x = σf x := fun x => rfl
  refine ⟨σ, fun v => hσ v ▸ hσA v, ?_⟩
  -- the only out-neighbour of `(x,2)` besides `(x,1)` is `(σ x, 0)`
  have huniq : ∀ x y, H.Adj (x, 2) (y, 0) → y = σ x := by
    intro x y hxy
    by_contra hne
    have hs : ({(x, 1), (y, 0), (σf x, 0)} : Set (V × Fin 3)) ⊆ H.neighborSet (x, 2) := by
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · exact h12 x
      · exact hxy
      · exact hσH x
    have := Set.ncard_le_ncard hs (hfin _)
    rw [hcard, Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simpa [← hσ] using hne)] at this
    omega
  obtain ⟨v0⟩ : Nonempty V := ⟨a.1⟩
  let O : Set V := {x | ∃ k : ℕ, (σ ^ k) v0 = x}
  have hn := orderOf_pos σ
  have hO_succ : ∀ x ∈ O, σ x ∈ O := by
    rintro x ⟨k, rfl⟩; exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have hO_pred : ∀ x ∈ O, σ.symm x ∈ O := by
    rintro x ⟨k, rfl⟩
    refine ⟨k + (orderOf σ - 1), ?_⟩
    apply σ.injective
    rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ', show k + (orderOf σ - 1) + 1 =
      k + orderOf σ by omega, pow_add, pow_orderOf_eq_one, mul_one]
  have hclosed : ∀ q r, q.1 ∈ O → H.Adj q r → r.1 ∈ O := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hx hxy
    have := hle _ _ hxy
    rw [splitG_adj] at this
    rcases this with ⟨h, -⟩ | ⟨hi, hj, -⟩ | ⟨hi, hj, -⟩
    · simp at h; rw [← h]; exact hx
    · simp at hi hj; subst hi; subst hj
      rw [huniq x y hxy]; exact hO_succ x hx
    · simp at hi hj; subst hi; subst hj
      have h1 := huniq y x hxy.symm
      have h2 := hO_pred _ hx
      simp only at h2 ⊢
      rw [h1, Equiv.symm_apply_apply] at h2
      exact h2
  have hreach : ∀ q r, H.Reachable q r := by
    intro q r
    have := p.toSubgraph_connected.preconnected ⟨q, (Walk.mem_verts_toSubgraph _).2 (hsupp q)⟩
      ⟨r, (Walk.mem_verts_toSubgraph _).2 (hsupp r)⟩
    obtain ⟨w⟩ := this
    let f : p.toSubgraph.coe →g p.toSubgraph.spanningCoe := ⟨Subtype.val, fun h => h⟩
    exact ⟨w.map f⟩
  have hall : ∀ x, x ∈ O := by
    intro x
    have hS : ∀ q r, q ∈ {q : V × Fin 3 | q.1 ∈ O} → H.Adj q r → r ∈ {q : V × Fin 3 | q.1 ∈ O} :=
      fun q r hq h => hclosed q r hq h
    obtain ⟨w⟩ := hreach (v0, 0) (x, 0)
    have key : ∀ {q r : V × Fin 3} (w : H.Walk q r), q.1 ∈ O → r.1 ∈ O := by
      intro q r w
      induction w with
      | nil => exact id
      | cons h _ ih => exact fun hq => ih (hclosed _ _ hq h)
    exact key w ⟨0, rfl⟩
  intro v w
  obtain ⟨a', ha⟩ := hall v
  obtain ⟨b, hb⟩ := hall w
  refine ⟨b + (orderOf σ * a' - a'), ?_⟩
  rw [← ha, ← hb, ← Equiv.Perm.mul_apply, ← pow_add]
  congr 1
  rw [show b + (orderOf σ * a' - a') + a' = b + orderOf σ * a' by
    have : a' ≤ orderOf σ * a' := Nat.le_mul_of_pos_left a' hn
    omega, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]

end PlanarHC

-- ===== Wire =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PlanarHC
open SimpleGraph Classical

variable {V : Type} [Fintype V] (A : V → V → Prop) (len : V → ℕ)

/-- points of the wire graph: vertex `v` becomes the path `(v,0) - ... - (v, len v - 1)` -/
abbrev WP := Σ v : V, Fin (len v)

def wireRel (p q : WP len) : Prop :=
  (p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨ (p.2.val + 1 = len p.1 ∧ q.2.val = 0 ∧ A p.1 q.1)

/-- The wire graph: vertex `v` is a path of `len v` points, an arc `u → w` joins the last point of
`u` to the first point of `w`. -/
def wireG : SimpleGraph (WP len) := SimpleGraph.fromRel (wireRel A len)

theorem wireG_adj (p q : WP len) :
    (wireG A len).Adj p q ↔ p ≠ q ∧ (wireRel A len p q ∨ wireRel A len q p) := by
  simp [wireG]

variable {len}
theorem wp_eq {p q : WP len} : p = q ↔ p.1 = q.1 ∧ p.2.val = q.2.val := by
  obtain ⟨v, j⟩ := p; obtain ⟨w, k⟩ := q
  constructor
  · rintro h; cases h; simp
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    subst h1
    simp [Fin.ext h2]

variable (hlen : ∀ v, 3 ≤ len v)
include hlen

/-- successor point along a successor permutation -/
def nx (σ : Equiv.Perm V) (p : WP len) : WP len :=
  if h : p.2.val + 1 < len p.1 then ⟨p.1, ⟨p.2.val + 1, h⟩⟩
  else ⟨σ p.1, ⟨0, by have := hlen (σ p.1); omega⟩⟩

/-- predecessor point -/
def pv (σ : Equiv.Perm V) (p : WP len) : WP len :=
  if h : 0 < p.2.val then ⟨p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩⟩
  else ⟨σ.symm p.1, ⟨len (σ.symm p.1) - 1, by have := hlen (σ.symm p.1); omega⟩⟩

theorem nx_lt (σ : Equiv.Perm V) (p : WP len) (h : p.2.val + 1 < len p.1) :
    nx hlen σ p = ⟨p.1, ⟨p.2.val + 1, h⟩⟩ := by unfold nx; rw [dif_pos h]
theorem nx_ge (σ : Equiv.Perm V) (p : WP len) (h : ¬ p.2.val + 1 < len p.1) :
    nx hlen σ p = ⟨σ p.1, ⟨0, by have := hlen (σ p.1); omega⟩⟩ := by unfold nx; rw [dif_neg h]
theorem pv_pos (σ : Equiv.Perm V) (p : WP len) (h : 0 < p.2.val) :
    pv hlen σ p = ⟨p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩⟩ := by unfold pv; rw [dif_pos h]
theorem pv_zero (σ : Equiv.Perm V) (p : WP len) (h : ¬ 0 < p.2.val) :
    pv hlen σ p = ⟨σ.symm p.1, ⟨len (σ.symm p.1) - 1, by have := hlen (σ.symm p.1); omega⟩⟩ := by
  unfold pv; rw [dif_neg h]

theorem nx_pv (σ : Equiv.Perm V) (p : WP len) : nx hlen σ (pv hlen σ p) = p := by
  have hp := p.2.isLt
  by_cases h : 0 < p.2.val
  · rw [pv_pos hlen σ p h, nx_lt hlen σ _ (by simp; omega), wp_eq]; simp; omega
  · rw [pv_zero hlen σ p h, nx_ge hlen σ _ (by simp; have := hlen (σ.symm p.1); omega), wp_eq]
    simp; omega

theorem pv_nx (σ : Equiv.Perm V) (p : WP len) : pv hlen σ (nx hlen σ p) = p := by
  have hp := p.2.isLt
  by_cases h : p.2.val + 1 < len p.1
  · rw [nx_lt hlen σ p h, pv_pos hlen σ _ (by simp), wp_eq]; simp
  · rw [nx_ge hlen σ p h, pv_zero hlen σ _ (by simp), wp_eq]; simp; omega

theorem nx_ne (σ : Equiv.Perm V) (p : WP len) : nx hlen σ p ≠ p := by
  have := hlen p.1
  by_cases h : p.2.val + 1 < len p.1
  · rw [nx_lt hlen σ p h, Ne, wp_eq]; simp
  · rw [nx_ge hlen σ p h, Ne, wp_eq]; simp; omega

theorem nx_ne_pv (σ : Equiv.Perm V) (p : WP len) : nx hlen σ p ≠ pv hlen σ p := by
  have := hlen p.1
  have hp := p.2.isLt
  by_cases h1 : p.2.val + 1 < len p.1 <;> by_cases h2 : 0 < p.2.val
  · rw [nx_lt hlen σ p h1, pv_pos hlen σ p h2, Ne, wp_eq]; simp; omega
  · rw [nx_lt hlen σ p h1, pv_zero hlen σ p h2, Ne, wp_eq]; simp
    intro h3; have := hlen (σ.symm p.1); rw [← h3] at this ⊢; omega
  · rw [nx_ge hlen σ p h1, pv_pos hlen σ p h2, Ne, wp_eq]; simp; omega
  · omega

/-- the cycle subgraph of the wire graph determined by a successor permutation -/
def cycW (σ : Equiv.Perm V) : SimpleGraph (WP len) :=
  SimpleGraph.fromRel (fun p q => q = nx hlen σ p)

theorem cycW_nbrs (σ : Equiv.Perm V) (p : WP len) :
    (cycW hlen σ).neighborSet p = {nx hlen σ p, pv hlen σ p} := by
  ext q
  simp only [cycW, mem_neighborSet, fromRel_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h | h⟩
    · exact Or.inl h
    · right; rw [h, pv_nx]
  · rintro (h | h)
    · refine ⟨fun e => nx_ne hlen σ p (by rw [← h, e]), Or.inl h⟩
    · refine ⟨fun e => ?_, Or.inr (by rw [h, nx_pv])⟩
      have := nx_ne hlen σ q; rw [h, nx_pv] at this; exact this (e.trans h)

theorem cycW_le (σ : Equiv.Perm V) (hσ : ∀ v, A v (σ v)) : cycW hlen σ ≤ wireG A len := by
  have key : ∀ p, wireRel A len p (nx hlen σ p) := by
    intro p
    by_cases h : p.2.val + 1 < len p.1
    · rw [nx_lt hlen σ p h]; left; exact ⟨rfl, rfl⟩
    · rw [nx_ge hlen σ p h]; right; exact ⟨by have := p.2.isLt; omega, rfl, hσ p.1⟩
  intro p q h
  simp only [cycW, fromRel_adj] at h
  rw [wireG_adj]
  obtain ⟨hne, h | h⟩ := h
  · exact ⟨hne, Or.inl (h ▸ key p)⟩
  · exact ⟨hne, Or.inr (h ▸ key q)⟩

theorem cycW_isCycles (σ : Equiv.Perm V) : (cycW hlen σ).IsCycles := by
  intro p _
  rw [cycW_nbrs, Set.ncard_pair (nx_ne_pv hlen σ p)]

theorem cycW_adj_nx (σ : Equiv.Perm V) (p : WP len) : (cycW hlen σ).Adj p (nx hlen σ p) := by
  rw [← mem_neighborSet, cycW_nbrs]; simp

theorem cycW_reach (σ : Equiv.Perm V) (v0 : V) (k : ℕ) : ∀ x, (σ ^ k) v0 = x → ∀ j (hj : j < len x),
    (cycW hlen σ).Reachable ⟨v0, ⟨0, by have := hlen v0; omega⟩⟩ ⟨x, ⟨j, hj⟩⟩ := by
  have hin : ∀ x : V, ∀ j (hj : j < len x),
      (cycW hlen σ).Reachable ⟨x, ⟨0, by have := hlen x; omega⟩⟩ ⟨x, ⟨j, hj⟩⟩ := by
    intro x j
    induction j with
    | zero => intro _; exact Reachable.refl _
    | succ j ih =>
      intro hj
      refine (ih (by omega)).trans ?_
      have := cycW_adj_nx hlen σ ⟨x, ⟨j, by omega⟩⟩
      rw [nx_lt hlen σ _ (by simpa using hj)] at this
      exact this.reachable
  have hstep : ∀ x : V, (cycW hlen σ).Reachable ⟨x, ⟨0, by have := hlen x; omega⟩⟩
      ⟨σ x, ⟨0, by have := hlen (σ x); omega⟩⟩ := by
    intro x
    refine (hin x (len x - 1) (by have := hlen x; omega)).trans ?_
    have := cycW_adj_nx hlen σ ⟨x, ⟨len x - 1, by have := hlen x; omega⟩⟩
    rw [nx_ge hlen σ _ (by simp; have := hlen x; omega)] at this
    exact this.reachable
  induction k with
  | zero => intro x hx; simp at hx; subst hx; exact hin v0
  | succ k ih =>
    intro x hx j hj
    have h1 := (ih _ rfl 0 (by have := hlen ((σ ^ k) v0); omega)).trans (hstep ((σ ^ k) v0))
    have e : σ ((σ ^ k) v0) = x := by rw [← hx, pow_succ', Equiv.Perm.mul_apply]
    subst e
    exact h1.trans (hin _ j hj)

theorem wire_ham_of_dhc [Nonempty V] (h : DHC A) :
    ∃ (a : WP len) (p : (wireG A len).Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨σ, hσ, horb⟩ := h
  obtain ⟨v0⟩ := ‹Nonempty V›
  let a0 : WP len := ⟨v0, ⟨0, by have := hlen v0; omega⟩⟩
  have hcyc := cycW_isCycles hlen σ
  have hne : ((cycW hlen σ).neighborSet a0).Nonempty := by
    rw [cycW_nbrs]; simp
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := (cycW hlen σ).connectedComponentMk a0) rfl hne
  refine ⟨a0, p.mapLe (cycW_le A hlen σ hσ), ?_⟩
  apply ham_of_cycle' _ ((Walk.isCycle_mapLe _).2 hp)
  rintro ⟨x, j⟩
  rw [Walk.support_mapLe_eq_support, ← Walk.mem_verts_toSubgraph, hverts,
    ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  obtain ⟨k, hk⟩ := horb v0 x
  exact (cycW_reach hlen σ v0 k x hk j.val j.isLt).symm


/-- neighbours of an interior point of a wire -/
theorem wireG_nbrs_mid (p : WP len) (h0 : 0 < p.2.val) (h1 : p.2.val + 1 < len p.1) :
    (wireG A len).neighborSet p =
      {⟨p.1, ⟨p.2.val - 1, by omega⟩⟩, ⟨p.1, ⟨p.2.val + 1, h1⟩⟩} := by
  ext q
  simp only [mem_neighborSet, wireG_adj, wireRel, Set.mem_insert_iff, Set.mem_singleton_iff, wp_eq,
    Fin.val_mk]
  have hq := q.2.isLt
  constructor
  · rintro ⟨-, (⟨e1, e2⟩ | ⟨e1, -⟩) | (⟨e1, e2⟩ | ⟨-, e2, -⟩)⟩
    · right; exact ⟨e1.symm, by omega⟩
    · omega
    · left; exact ⟨e1, by omega⟩
    · omega
  · rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
    · refine ⟨fun e => ?_, Or.inr (Or.inl ⟨e1, by omega⟩)⟩
      rw [wp_eq] at e; omega
    · refine ⟨fun e => ?_, Or.inl (Or.inl ⟨e1.symm, by omega⟩)⟩
      rw [wp_eq] at e; omega

theorem wireG_nbr_last (p q : WP len) (h1 : p.2.val + 1 = len p.1) (hl : 3 ≤ len p.1)
    (hq : (wireG A len).Adj p q) : (q.1 = p.1 ∧ q.2.val + 2 = len p.1) ∨ (q.2.val = 0 ∧ A p.1 q.1) := by
  rw [wireG_adj] at hq
  have := q.2.isLt
  rcases hq with ⟨-, (⟨e1, e2⟩ | ⟨-, e2, e3⟩) | (⟨e1, e2⟩ | ⟨-, e2, -⟩)⟩
  · have : q.2.val < len p.1 := by rw [e1]; exact q.2.isLt
    omega
  · exact Or.inr ⟨e2, e3⟩
  · exact Or.inl ⟨e1, by omega⟩
  · omega

theorem wireG_nbr_first (p q : WP len) (h0 : p.2.val = 0) (hl : 3 ≤ len p.1)
    (hq : (wireG A len).Adj p q) : (q.1 = p.1 ∧ q.2.val = 1) ∨ (q.2.val + 1 = len q.1 ∧ A q.1 p.1) := by
  rw [wireG_adj] at hq
  have := q.2.isLt
  rcases hq with ⟨-, (⟨e1, e2⟩ | ⟨e1, -, -⟩) | (⟨e1, e2⟩ | ⟨e1, -, e3⟩)⟩
  · exact Or.inl ⟨e1.symm, by omega⟩
  · omega
  · omega
  · exact Or.inr ⟨e1, e3⟩

theorem wire_dhc_of_ham {a : WP len} (p : (wireG A len).Walk a a)
    (hp : p.IsHamiltonianCycle) : DHC A := by
  classical
  let H : SimpleGraph (WP len) := p.toSubgraph.spanningCoe
  have hsupp : ∀ q, q ∈ p.support := fun q => hp.mem_support q
  have hcard : ∀ q, (H.neighborSet q).ncard = 2 := fun q => by
    have := hp.isCycle.ncard_neighborSet_toSubgraph_eq_two (hsupp q)
    rw [← this]; rfl
  have hle : ∀ q r, H.Adj q r → (wireG A len).Adj q r := fun q r h => h.adj_sub
  have hfin : ∀ q, (H.neighborSet q).Finite := fun q => Set.toFinite _
  let pt : (v : V) → (j : ℕ) → j < len v → WP len := fun v j h => ⟨v, ⟨j, h⟩⟩
  -- interior points use both wire edges
  have hmid : ∀ q : WP len, 0 < q.2.val → ∀ h1 : q.2.val + 1 < len q.1,
      H.neighborSet q = {pt q.1 (q.2.val - 1) (by have := q.2.isLt; omega), pt q.1 (q.2.val + 1) h1} := by
    intro q h0 h1
    apply Set.eq_of_subset_of_ncard_le
    · intro r hr; rw [← wireG_nbrs_mid A hlen q h0 h1]; exact hle _ _ hr
    · rw [hcard, Set.ncard_pair (by rw [Ne, wp_eq]; simp only [pt, Fin.val_mk]; omega)]
    · exact Set.toFinite _
  have hwire : ∀ v j (h : j + 1 < len v), H.Adj (pt v j (by omega)) (pt v (j + 1) h) := by
    intro v j h
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have := hmid (pt v 1 h) (show 0 < 1 by omega) (show 1 + 1 < len v by have := hlen v; omega)
      have hm : pt v 0 (by omega) ∈ H.neighborSet (pt v 1 h) := by rw [this]; simp [pt]
      exact hm.symm
    · have := hmid (pt v j (by omega)) hj h
      have hm : pt v (j + 1) h ∈ H.neighborSet (pt v j (by omega)) := by rw [this]; simp [pt]
      exact hm
  let last : (v : V) → WP len := fun v => pt v (len v - 1) (by have := hlen v; omega)
  let first : (v : V) → WP len := fun v => pt v 0 (by have := hlen v; omega)
  have hlast_prev : ∀ v, H.Adj (last v) (pt v (len v - 2) (by have := hlen v; omega)) := by
    intro v
    have := hwire v (len v - 2) (by have := hlen v; omega)
    have e : len v - 2 + 1 = len v - 1 := by have := hlen v; omega
    simp only [e] at this
    exact this.symm
  have hfirst_next : ∀ v, H.Adj (first v) (pt v 1 (by have := hlen v; omega)) := fun v =>
    hwire v 0 (by have := hlen v; omega)
  -- the other neighbour of a last point
  have hout : ∀ x, ∃ y, A x y ∧ H.Adj (last x) (first y) := by
    intro x
    obtain ⟨r, hr, hne⟩ := Set.exists_ne_of_one_lt_ncard (s := H.neighborSet (last x))
      (by rw [hcard]; omega) (pt x (len x - 2) (by have := hlen x; omega))
    have := wireG_nbr_last A hlen (last x) r (show len x - 1 + 1 = len x by have := hlen x; omega)
      (hlen x) (hle _ _ hr)
    rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have e2' : r.2.val + 2 = len x := e2
      exact absurd (show r = pt x (len x - 2) (by have := hlen x; omega) from
        wp_eq.2 ⟨e1, show r.2.val = len x - 2 by omega⟩) hne
    · refine ⟨r.1, e2, ?_⟩
      have : r = first r.1 := wp_eq.2 ⟨rfl, by simp [first, pt, e1]⟩
      rw [← this]; exact hr
  choose σf hσA hσH using hout
  have hinj : Function.Injective σf := by
    intro x x' h
    by_contra hxx
    have hs : ({pt (σf x) 1 (by have := hlen (σf x); omega), last x, last x'} : Set (WP len)) ⊆
        H.neighborSet (first (σf x)) := by
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · exact hfirst_next _
      · exact (hσH x).symm
      · have := (hσH x').symm; rw [← h] at this; exact this
    have := Set.ncard_le_ncard hs (hfin _)
    rw [hcard, Set.ncard_insert_of_notMem, Set.ncard_pair] at this
    · omega
    · rw [Ne, wp_eq]; simp only [last, pt]; exact fun e => hxx e.1
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, wp_eq, last, pt, Fin.val_mk, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact absurd h.2 (by have := hlen x; omega)
      · exact absurd h.2 (by have := hlen x'; omega)
  let σ : Equiv.Perm V := Equiv.ofBijective σf hinj.bijective_of_finite
  have hσ : ∀ x, σ x = σf x := fun x => rfl
  refine ⟨σ, fun v => hσ v ▸ hσA v, ?_⟩
  have huniq : ∀ x y, H.Adj (last x) (first y) → y = σ x := by
    intro x y hxy
    by_contra hne
    have hs : ({pt x (len x - 2) (by have := hlen x; omega), first y, first (σf x)} : Set (WP len)) ⊆
        H.neighborSet (last x) := by
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl | rfl
      · exact hlast_prev x
      · exact hxy
      · exact hσH x
    have := Set.ncard_le_ncard hs (hfin _)
    rw [hcard, Set.ncard_insert_of_notMem, Set.ncard_pair] at this
    · omega
    · rw [Ne, wp_eq]; simp only [first, pt, Fin.val_mk, and_true]; rw [← hσ]; exact hne
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, wp_eq, first, pt, Fin.val_mk, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact absurd h.2 (by have := hlen x; omega)
      · exact absurd h.2 (by have := hlen x; omega)
  obtain ⟨v0⟩ : Nonempty V := ⟨a.1⟩
  let O : Set V := {x | ∃ k : ℕ, (σ ^ k) v0 = x}
  have hn := orderOf_pos σ
  have hO_succ : ∀ x ∈ O, σ x ∈ O := by
    rintro x ⟨k, rfl⟩; exact ⟨k + 1, by rw [pow_succ', Equiv.Perm.mul_apply]⟩
  have hO_pred : ∀ x ∈ O, σ.symm x ∈ O := by
    rintro x ⟨k, rfl⟩
    refine ⟨k + (orderOf σ - 1), ?_⟩
    apply σ.injective
    rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ', show k + (orderOf σ - 1) + 1 =
      k + orderOf σ by omega, pow_add, pow_orderOf_eq_one, mul_one]
  have hclosed : ∀ q r, q.1 ∈ O → H.Adj q r → r.1 ∈ O := by
    intro q r hq hqr
    have := hle _ _ hqr
    rw [wireG_adj] at this
    rcases this with ⟨-, (⟨e1, -⟩ | ⟨e1, e2, -⟩) | (⟨e1, -⟩ | ⟨e1, e2, -⟩)⟩
    · rw [← e1]; exact hq
    · have hqx : q = last q.1 := wp_eq.2 ⟨rfl, by simp [last, pt]; omega⟩
      have hry : r = first r.1 := wp_eq.2 ⟨rfl, by simp [first, pt, e2]⟩
      rw [hqx, hry] at hqr
      rw [huniq _ _ hqr]; exact hO_succ _ hq
    · rw [e1]; exact hq
    · have hrx : r = last r.1 := wp_eq.2 ⟨rfl, by simp [last, pt]; omega⟩
      have hqy : q = first q.1 := wp_eq.2 ⟨rfl, by simp [first, pt, e2]⟩
      rw [hrx, hqy] at hqr
      have h1 := huniq _ _ hqr.symm
      have h2 := hO_pred _ hq
      rw [h1, Equiv.symm_apply_apply] at h2
      exact h2
  have hreach : ∀ q r, H.Reachable q r := by
    intro q r
    have := p.toSubgraph_connected.preconnected ⟨q, (Walk.mem_verts_toSubgraph _).2 (hsupp q)⟩
      ⟨r, (Walk.mem_verts_toSubgraph _).2 (hsupp r)⟩
    obtain ⟨w⟩ := this
    let f : p.toSubgraph.coe →g p.toSubgraph.spanningCoe := ⟨Subtype.val, fun h => h⟩
    exact ⟨w.map f⟩
  have hall : ∀ x, x ∈ O := by
    intro x
    obtain ⟨w⟩ := hreach (first v0) (first x)
    have key : ∀ {q r : WP len} (w : H.Walk q r), q.1 ∈ O → r.1 ∈ O := by
      intro q r w
      induction w with
      | nil => exact id
      | cons h _ ih => exact fun hq => ih (hclosed _ _ hq h)
    exact key w ⟨0, rfl⟩
  intro v w
  obtain ⟨a', ha⟩ := hall v
  obtain ⟨b, hb⟩ := hall w
  refine ⟨b + (orderOf σ * a' - a'), ?_⟩
  rw [← ha, ← hb, ← Equiv.Perm.mul_apply, ← pow_add]
  congr 1
  rw [show b + (orderOf σ * a' - a') + a' = b + orderOf σ * a' by
    have : a' ≤ orderOf σ * a' := Nat.le_mul_of_pos_left a' hn
    omega, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]

theorem wire_ham_iff [Nonempty V] :
    (∃ (a : WP len) (p : (wireG A len).Walk a a), p.IsHamiltonianCycle) ↔ DHC A :=
  ⟨fun ⟨_, p, hp⟩ => wire_dhc_of_ham A hlen p hp, wire_ham_of_dhc A hlen⟩

end PlanarHC

-- ===== PlanarSub =====

namespace RobertsonSeymour1986.GM5

theorem isPlanar_of_embedding {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsPlanar H) (φ : G →g H) (hφ : Function.Injective φ) : IsPlanar G := by
  obtain ⟨D⟩ := hH
  exact ⟨{
    vertex := fun v => D.vertex (φ v)
    vertex_injective := D.vertex_injective.comp hφ
    arc := fun h => D.arc (φ.map_rel h)
    arc_injective := fun h => D.arc_injective (φ.map_rel h)
    arc_reverse := fun h => D.arc_reverse (φ.map_rel h)
    arc_avoids_vertices := fun h t x hx => by
      rcases D.arc_avoids_vertices (φ.map_rel h) t (φ x) hx with h1 | h1
      · exact Or.inl (hφ h1)
      · exact Or.inr (hφ h1)
    arcs_meet_only_at_endpoints := fun h k s t hst => by
      rcases D.arcs_meet_only_at_endpoints (φ.map_rel h) (φ.map_rel k) s t hst with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3
      · exact Or.inl ⟨hφ h1, hφ h2⟩
      · exact Or.inr (Or.inl ⟨hφ h1, hφ h2⟩)
      · exact Or.inr (Or.inr h3) }⟩

end RobertsonSeymour1986.GM5

-- ===== Graph =====

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace PlanarHC
namespace PCNF
open Runs
variable (F : PCNF)

/-! ### the final stage as a wire graph -/

/-- the final instance (no XOR pairs left) -/
noncomputable abbrev FI : Inst := (F.stg F.NN 0).inst

theorem FI_X : F.FI.X = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  rintro ⟨a, b⟩ hab
  rw [Stage.mem_X] at hab
  change F.presX F.NN 0 (a.1, b.1) at hab
  rcases hab with ⟨h, -⟩ | ⟨q', h1, h2, -⟩
  · omega
  · omega

theorem FI_hasTour_iff : F.FI.HasTour ↔ DHC F.FI.arcRel := by
  rw [Inst.hasTour_iff_dhc F.FI_X]; rfl

/-- wire length of a present vertex -/
def flen (v : F.FI.V) : ℕ := (F.wlist v.1).length

theorem wireOK_pres (v : Code) (hv : F.presV F.NN 0 v) : wireOK (F.wlist v) := by
  obtain ⟨k, a, b, x⟩ := v
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | omega | (simp [presV] at hv)
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨ha, rfl, rfl⟩ := hv; exact F.wireOK_vc a ha
  · obtain ⟨ha, rfl, rfl⟩ := hv; exact F.wireOK_sv a ha
  · obtain ⟨ha, hb, rfl⟩ := hv; exact F.wireOK_dv a b ha hb
  · obtain ⟨ha, hb, rfl⟩ := hv; exact F.wireOK_ev a b
  · obtain ⟨ha, rfl, hx⟩ := hv; exact F.wireOK_P a x hx
  · obtain ⟨hx, hl⟩ := hv
    rcases hl with ⟨rfl, ha, -⟩ | ⟨hb1, hc, -⟩
    · exact F.wireOK_Lfin a x ha hx
    · obtain ⟨ι, rfl⟩ : ∃ ι, b = ι + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hc
      exact F.wireOK_Lseg a ι x hc hx
  · obtain ⟨rfl, hc, -⟩ := hv; exact F.wireOK_R a b hc

theorem flen_ge (v : F.FI.V) : 3 ≤ F.flen v := (F.wireOK_pres v.1 v.2).1

/-- the wire graph of the final stage -/
noncomputable abbrev FG : SimpleGraph (WP F.flen) := wireG F.FI.arcRel F.flen

instance FI_nonempty : Nonempty F.FI.V := ⟨⟨(1, 0, 0, 0), by
  change F.presV F.NN 0 (1, 0, 0, 0); exact ⟨Nat.zero_le _, rfl, rfl⟩⟩⟩

theorem sat_iff_FG : F.Sat ↔ ∃ (a : WP F.flen) (p : F.FG.Walk a a), p.IsHamiltonianCycle := by
  rw [← F.base_iff, F.base_final, F.FI_hasTour_iff]
  convert (wire_ham_iff F.FI.arcRel F.flen_ge).symm


/-! ### the grid embedding -/

theorem chain_getElem {α : Type} {R : α → α → Prop} : ∀ {l : List α} (_ : l.IsChain R) (i : ℕ)
    (hi : i + 1 < l.length), R l[i] l[i+1]
  | [], _, i, hi => by simp at hi
  | [a], _, i, hi => by simp at hi
  | a :: b :: l, h, 0, hi => by simp at h ⊢; exact h.1
  | a :: b :: l, h, i + 1, hi => by
    simp only [List.isChain_cons_cons] at h
    simp only [List.getElem_cons_succ]
    exact chain_getElem h.2 i (by simp at hi ⊢; omega)

/-- the grid point of a wire position -/
def psi (a : WP F.flen) : ℕ × ℕ := (F.wlist a.1.1)[a.2.val]'a.2.isLt

theorem psi_mem (a : WP F.flen) : F.psi a ∈ F.wlist a.1.1 := List.getElem_mem _

theorem psi_inj : Function.Injective F.psi := by
  intro a b h
  have hv : a.1.1 = b.1.1 :=
    F.wires_disjoint _ _ a.1.2 b.1.2 (F.psi a) (F.psi_mem a) (by rw [h]; exact F.psi_mem b)
  obtain ⟨⟨v, hv1⟩, i⟩ := a
  obtain ⟨⟨w, hw1⟩, j⟩ := b
  simp only at hv; subst hv
  have hnd := (F.wireOK_pres v hv1).2.2
  unfold psi at h; simp only at h
  have := (List.Nodup.getElem_inj_iff hnd).1 h
  rw [wp_eq]; exact ⟨rfl, this⟩

theorem psi_adj (a b : WP F.flen) (h : F.FG.Adj a b) : gadj (F.psi a) (F.psi b) := by
  have key : ∀ a b : WP F.flen, wireRel F.FI.arcRel F.flen a b → gadj (F.psi a) (F.psi b) := by
    intro a b hr
    rcases hr with ⟨he, hs⟩ | ⟨hl, h0, ⟨e, htl, hhd⟩⟩
    · obtain ⟨⟨v, hv1⟩, i⟩ := a
      obtain ⟨⟨w, hw1⟩, j⟩ := b
      simp only at he hs; cases he
      unfold psi; simp only
      have hj := j.isLt
      simp only [flen] at hj
      have hc := chain_getElem (F.wireOK_pres v hv1).2.1 i.val (by omega)
      simp only [hs] at hc; exact hc
    · have harc := F.arcs_final e.1 e.2
      have hlast : (F.wlist a.1.1).getLast? = some (F.psi a) := by
        unfold psi; rw [List.getLast?_eq_getElem?]; unfold flen at hl
        rw [List.getElem?_eq_getElem (by omega)]; congr 2; omega
      have hhead : (F.wlist b.1.1).head? = some (F.psi b) := by
        have hb := b.2.isLt
        unfold flen at hb
        unfold psi; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 2; omega
      have htl' : F.tlU e.1 = a.1.1 := by rw [← htl]; rfl
      have hhd' : F.hdU e.1 = b.1.1 := by rw [← hhd]; rfl
      rw [htl', hhd'] at harc
      exact harc _ hlast _ hhead
  simp only [FG, wireG, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h1 | h1
  · exact key a b h1
  · exact gadj_symm (key b a h1)


/-! ### coordinate bounds -/

theorem bnd_vc (t : ℕ) (ht : t ≤ 2 * F.n) (p : ℕ × ℕ) (h : p ∈ F.wlist (0, t, 0, 0)) :
    p.1 ≤ F.XR ∧ p.2 ≤ F.Zb + 5 := by
  have hg := F.vc_gap t ht
  have hin : F.vcIn t ≤ F.XR - 1 := by
    unfold vcIn; split_ifs
    · omega
    · have := F.Lc_le_XR (F.portCol ((t - 1) / 2) ((t - 1) % 2)) (by unfold portCol CC; split_ifs <;> omega)
      omega
  simp only [wlist] at h
  rw [mem_hB _ _ _ (by omega)] at h; omega

theorem bnd_sv (a : ℕ) (ha : a ≤ F.NN) (p : ℕ × ℕ) (h : p ∈ F.wlist (1, a, 0, 0)) :
    p.1 ≤ F.XR ∧ p.2 ≤ F.Zb + 5 := by
  have hXR := F.XR_ge; have hZ := F.Zb_eq; have hXS := XS_eq; have hYT := YTop_eq
  simp only [wlist] at h
  by_cases hp : a < F.NN
  · rw [if_pos hp] at h
    have hy : (if 1 ≤ a then ay (F.NN - a) + 1 else F.Zb + 1) ≤ F.Zb + 1 := by
      split_ifs <;> (try simp only [ay_eq]) <;> omega
    rw [mem_vB _ _ _ (by omega)] at h; omega
  · rw [if_neg hp] at h
    rw [List.mem_append, List.mem_append, mem_vB _ _ _ (by simp [ay_eq]; omega), mem_hF, mem_vF] at h
    simp only [ay_eq] at *; omega

theorem bnd_de (k j kk : ℕ) (hk : k = 2 ∨ k = 3) (hj : j < F.J) (hkk : kk < F.M) (p : ℕ × ℕ)
    (h : p ∈ F.wlist (k, j, kk, 0)) : p.1 ≤ F.XR ∧ p.2 ≤ F.Zb + 5 := by
  have hXR := F.XR_ge; have hZ := F.Zb_eq; have hXS := XS_eq
  have hs := F.slot_lt j kk hj hkk
  rcases hk with rfl | rfl
  · simp only [wlist] at h
    split_ifs at h
    · rw [List.mem_append, List.mem_singleton, mem_vF] at h
      simp only [ay_eq] at h; rcases h with rfl | h <;> (try simp only [ay_eq] at *) <;> omega
    · have hs2 := F.slot_lt j (F.M - 1) hj (by omega)
      rw [List.mem_append, mem_vB _ _ _ (by simp only [ay_eq]; omega)] at h
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, ay_eq] at h
      rcases h with (rfl | rfl) | h <;> (try simp only [ay_eq] at *) <;> omega
  · simp only [wlist, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> (try simp only [ay_eq] at *) <;> omega

theorem bnd_P (i x : ℕ) (hi : i < F.n) (hx : x < 8) (p : ℕ × ℕ) (h : p ∈ F.wlist (4, i, 0, x)) :
    p.1 ≤ F.XR ∧ p.2 ≤ F.Zb + 5 := by
  have hg := F.PL_gap i
  have hLX := F.Lc_le_XR (2 * (F.n - 1 - i) + 1) (by unfold CC; omega)
  have hL : F.PL i = F.Lc (2 * (F.n - 1 - i) + 1) := rfl
  have hLp : F.PLp i = F.Lc (2 * (F.n - 1 - i)) := rfl
  obtain ⟨a, b⟩ := p
  simp only [wlist] at h
  rw [← hL, ← hLp] at h; rw [← hL] at hLX
  interval_cases x <;> simp (disch := omega) only [↓reduceIte, Nat.reduceEqDiff, List.mem_append,
    List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, mem_hF, mem_hB, mem_vF, mem_vB,
    Prod.mk.injEq] at h <;> omega


theorem Yb_le_Zb : F.Yb ≤ F.Zb := by rw [F.Zb_eq]; simp [Yb, ay_eq]

theorem bnd_R (q ι : ℕ) (hc : F.crossesB q ι = true) (p : ℕ × ℕ) (h : p ∈ F.wlist (6, q, ι, 0)) :
    p.1 ≤ F.XR ∧ p.2 ≤ F.Zb + 5 := by
  have hX := F.Xch_lt_XR ι (F.crosses_valid q ι hc)
  have hyE := F.yEnd_ge q ι (F.crosses_lt q ι hc).1
  have hyL := F.yEnd_le q ι
  have := F.Yb_le_Zb
  simp only [wlist] at h
  split_ifs at h
  · rw [mem_vF] at h; omega
  · rw [mem_vB _ _ _ (by omega)] at h; omega

theorem bnd_seg (q ι x : ℕ) (hc : F.crossesB q ι = true) (hx : x < 8) (p : ℕ × ℕ)
    (h : p ∈ F.wlist (5, q, ι + 1, x)) : p.1 ≤ F.XR ∧ p.2 ≤ F.Zb + 5 := by
  obtain ⟨hb1, hb2⟩ := F.seg_bounds q ι hc
  have hX := F.Xch_lt_XR ι (F.crosses_valid q ι hc)
  have hXS := XS_eq
  have hq := (F.crosses_lt q ι hc).1
  have hYZ := F.Yb_le_Zb
  have hay : ay q + 3 ≤ F.Yb := by simp only [Yb, ay_eq]; omega
  obtain ⟨a, b⟩ := p
  simp only [wlist, show ι + 1 ≠ 0 by omega, if_false, Nat.add_sub_cancel] at h
  unfold rowx startDown startX at h
  rw [F.lstart_seg] at h
  rcases hl : F.lastX q ι with _ | ι'
  · rw [hl] at h
    simp only [Option.isNone_none, if_true, Bool.false_eq_true, if_false] at h
    interval_cases x <;>
      simp (disch := omega) only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceAdd, true_or,
        or_true, or_false, false_or, OfNat.ofNat_ne_zero, one_ne_zero, List.mem_append, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, mem_hF, mem_hB, Prod.mk.injEq] at h <;> omega
  · rw [hl] at h
    have h8 := hb2 ι' (by rw [F.lstart_seg]; exact hl)
    simp only [Option.isNone_some, Bool.false_eq_true, if_false] at h
    rcases hd : F.down ι' <;> simp only [hd, Bool.false_eq_true, if_false, if_true] at h <;>
    interval_cases x <;>
      simp (disch := omega) only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceAdd, true_or,
        or_true, or_false, false_or, OfNat.ofNat_ne_zero, one_ne_zero, List.mem_append, List.mem_cons,
        List.mem_singleton, List.not_mem_nil, mem_hF, mem_hB, Prod.mk.injEq] at h <;> omega

theorem bnd_fin (q x : ℕ) (hq : q < F.NN) (hx : x < 8) (p : ℕ × ℕ) (h : p ∈ F.wlist (5, q, 0, x)) :
    p.1 ≤ F.XR ∧ p.2 ≤ F.Zb + 5 := by
  have hXS := XS_eq
  have hYZ := F.Yb_le_Zb
  have hZ : F.Zb = F.Yb + 2 * F.NN := rfl
  set k := if x < 4 then x + 1 else x - 3 with hk
  have hk1 : 1 ≤ k := by rw [hk]; split_ifs <;> omega
  have hk4 : k ≤ 4 := by rw [hk]; split_ifs <;> omega
  have hv := F.rungCh_valid q (k - 1) hq (by omega)
  have hX := F.Xch_lt_XR _ hv
  have hyL := F.yEnd_le q (F.rungCh q (k - 1))
  obtain ⟨a, b⟩ := p
  have hmem : (a, b) ∈ (if x < 4 then F.cornerList q k else F.funList q k) := by
    simp only [wlist, if_true] at h
    rw [hk]
    split_ifs at h ⊢ <;> first | exact List.mem_reverse.1 h | exact h
  split_ifs at hmem with hx4
  · have hrow := F.rowx_le q 0 k hk4
    have hay : ay q = 3 + 6 * q := rfl
    have hYb : F.Yb = 3 + 6 * F.NN := rfl
    unfold cornerList cornerPre cornerXs at hmem
    rcases hs : F.lstart q 0 with _ | ι'
    · simp only [hs] at hmem
      split_ifs at hmem <;>
        simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
          List.nil_append, mem_hF, mem_vF, Prod.mk.injEq, false_or] at hmem <;> omega
    · simp only [hs, List.nil_append, List.mem_append, mem_hF, mem_vF] at hmem
      have hl : F.lastX q F.II = some ι' := by simpa [lstart, kappaIdx] using hs
      have hc' := ((F.lastX_spec q _ ι').1 hl).2.1
      have := F.Xch_lt ι' _ (F.crosses_valid q ι' hc') hv (F.crosses_lt_rung q ι' (k - 1) hq (by omega) hc')
      omega
  · have hc := F.rungCh_chC q (k - 1) hq (by omega)
    have hp := F.rungCh_chP q (k - 1) hq (by omega)
    have hlt := rpos_lt _ _ (k - 1) (F.rank_lt_DD q hq) (by omega)
    have hDN := F.DD_le (F.col q)
    have hXc : F.Xch (F.rungCh q (k - 1)) = F.Xc (F.col q) + 8 * F.chP (F.rungCh q (k - 1)) + 4 := by
      unfold Xch; rw [hc]
    have hL : F.Lc (F.col q) = F.Xc (F.col q) + 16 * F.DD (F.col q) := rfl
    have hLX := F.Lc_le_XR (F.col q) (F.col_lt q hq)
    rw [← hp] at hlt
    unfold funList at hmem; dsimp only at hmem
    split_ifs at hmem
    · rw [List.mem_append, mem_vF, mem_hF] at hmem; omega
    · rw [List.mem_append, mem_vF, mem_hB _ _ _ (by omega)] at hmem; omega

theorem wire_bound (v : Code) (hv : F.presV F.NN 0 v) (p : ℕ × ℕ) (h : p ∈ F.wlist v) :
    p.1 ≤ F.XR ∧ p.2 ≤ F.Zb + 5 := by
  obtain ⟨k, a, b, x⟩ := v
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
    rcases k with _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | omega | (simp [presV] at hv)
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨ha, rfl, rfl⟩ := hv; exact F.bnd_vc a ha p h
  · obtain ⟨ha, rfl, rfl⟩ := hv; exact F.bnd_sv a ha p h
  · obtain ⟨ha, hb, rfl⟩ := hv; exact F.bnd_de 2 a b (Or.inl rfl) ha hb p h
  · obtain ⟨ha, hb, rfl⟩ := hv; exact F.bnd_de 3 a b (Or.inr rfl) ha hb p h
  · obtain ⟨ha, rfl, hx⟩ := hv; exact F.bnd_P a x ha hx p h
  · obtain ⟨hx, hl⟩ := hv
    rcases hl with ⟨rfl, ha, -⟩ | ⟨hb1, hc, -⟩
    · exact F.bnd_fin a x ha hx p h
    · obtain ⟨ι, rfl⟩ : ∃ ι, b = ι + 1 := ⟨b - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hc
      exact F.bnd_seg a ι x hc hx p h
  · obtain ⟨rfl, hc, -⟩ := hv; exact F.bnd_R a b hc p h


/-! ### planarity of the wire graph -/

def theta : ℕ := F.XR + F.Zb + 6

theorem psi_lt (a : WP F.flen) : (F.psi a).1 < F.theta ∧ (F.psi a).2 < F.theta := by
  have := F.wire_bound a.1.1 a.1.2 (F.psi a) (F.psi_mem a)
  unfold theta; omega

theorem grid_of_gadj (x1 y1 x2 y2 : ℕ) (h : gadj (x1, y1) (x2, y2)) :
    |((x1 : ℕ) : ℤ) - ((x2 : ℕ) : ℤ)| + |((y1 : ℕ) : ℤ) - ((y2 : ℕ) : ℤ)| = 1 := by
  unfold gadj at h; simp only at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show ((x1 : ℕ) : ℤ) - (x2 : ℤ) = -1 by omega, show ((y1 : ℕ) : ℤ) - (y2 : ℤ) = 0 by omega]; simp
  · rw [show ((x1 : ℕ) : ℤ) - (x2 : ℤ) = 1 by omega, show ((y1 : ℕ) : ℤ) - (y2 : ℤ) = 0 by omega]; simp
  · rw [show ((x1 : ℕ) : ℤ) - (x2 : ℤ) = 0 by omega, show ((y1 : ℕ) : ℤ) - (y2 : ℤ) = -1 by omega]; simp
  · rw [show ((x1 : ℕ) : ℤ) - (x2 : ℤ) = 0 by omega, show ((y1 : ℕ) : ℤ) - (y2 : ℤ) = 1 by omega]; simp

/-- the embedding of the wire graph into the grid -/
noncomputable def gridHom : F.FG →g RobertsonSeymour1986.GM5.grid F.theta where
  toFun a := (⟨(F.psi a).1, (F.psi_lt a).1⟩, ⟨(F.psi a).2, (F.psi_lt a).2⟩)
  map_rel' := by
    intro a b h
    have hg := F.psi_adj a b h
    simp only [RobertsonSeymour1986.GM5.grid]
    exact grid_of_gadj _ _ _ _ hg

theorem gridHom_inj : Function.Injective F.gridHom := by
  intro a b h
  apply F.psi_inj
  simp only [gridHom, RelHom.coeFn_mk, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Prod.ext h.1 h.2

theorem FG_planar : RobertsonSeymour1986.GM5.IsPlanar F.FG := by
  have hθ : F.theta = (F.theta - 1) + 1 := by unfold theta; omega
  have hgrid := (TermCycDich.all_red_grid (F.theta - 1)).1
  rw [← hθ] at hgrid
  exact RobertsonSeymour1986.GM5.isPlanar_of_embedding hgrid F.gridHom F.gridHom_inj


/-! ### a computable enumeration of the present vertices and grid points -/

def presVb (v : Code) : Bool :=
  match v with
  | (0, a, b, x) => decide (a ≤ 2 * F.n) && b == 0 && x == 0
  | (1, a, b, x) => decide (a ≤ F.NN) && b == 0 && x == 0
  | (2, a, b, x) => decide (a < F.J) && decide (b < F.M) && x == 0
  | (3, a, b, x) => decide (a < F.J) && decide (b < F.M) && x == 0
  | (4, a, b, x) => decide (a < F.n) && b == 0 && decide (x < 8)
  | (5, a, b, x) => decide (x < 8) && ((b == 0 && decide (a < F.NN)) || (decide (1 ≤ b) && F.crossesB a (b - 1)))
  | (6, a, b, x) => x == 0 && F.crossesB a b
  | _ => false

theorem presVb_iff (v : Code) : F.presVb v = true ↔ F.presV F.NN 0 v := by
  obtain ⟨k, a, b, x⟩ := v
  rcases k with _ | _ | _ | _ | _ | _ | _ | k
  · simp [presVb, presV, and_assoc]
  · simp [presVb, presV, and_assoc]
  · simp [presVb, presV, and_assoc]
  · simp [presVb, presV, and_assoc]
  · simp [presVb, presV, and_assoc]
  · simp only [presVb, presV, ladP, doneOp, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, (⟨rfl, ha⟩ | ⟨hb, hc⟩)⟩
      · exact ⟨hx, Or.inl ⟨rfl, ha, ha⟩⟩
      · exact ⟨hx, Or.inr ⟨hb, hc, Or.inl (F.crosses_lt _ _ hc).1⟩⟩
    · rintro ⟨hx, (⟨rfl, ha, -⟩ | ⟨hb, hc, -⟩)⟩
      · exact ⟨hx, Or.inl ⟨rfl, ha⟩⟩
      · exact ⟨hx, Or.inr ⟨hb, hc⟩⟩
  · simp only [presVb, presV, doneOp, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨rfl, hc⟩; exact ⟨rfl, hc, Or.inl (F.crosses_lt _ _ hc).1⟩
    · rintro ⟨rfl, hc, -⟩; exact ⟨rfl, hc⟩
  · simp [presVb, presV]

def BB : ℕ := 2 * F.n + F.NN + F.J + F.M + F.II + 2

def vlist : List Code :=
  (List.range 7 ×ˢ (List.range F.BB ×ˢ (List.range F.BB ×ˢ List.range 8))).filter F.presVb

theorem mem_vlist (v : Code) : v ∈ F.vlist ↔ F.presV F.NN 0 v := by
  unfold vlist
  rw [List.mem_filter, F.presVb_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    obtain ⟨k, a, b, x⟩ := v
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      rcases k with _ | _ | _ | _ | _ | _ | _ | k
      all_goals first | omega | (simp [presV] at h)
    simp only [List.mem_product, List.mem_range]
    unfold BB
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨ha, rfl, rfl⟩ := h; omega
    · obtain ⟨ha, rfl, rfl⟩ := h; omega
    · obtain ⟨ha, hb, rfl⟩ := h; omega
    · obtain ⟨ha, hb, rfl⟩ := h; omega
    · obtain ⟨ha, rfl, hx⟩ := h; omega
    · obtain ⟨hx, hl⟩ := h
      rcases hl with ⟨rfl, ha, -⟩ | ⟨hb1, hc, -⟩
      · omega
      · have := F.crosses_lt _ _ hc; omega
    · obtain ⟨rfl, hc, -⟩ := h
      have := F.crosses_lt _ _ hc; omega

theorem vlist_nodup : F.vlist.Nodup := by
  unfold vlist
  exact (List.nodup_range.product (List.nodup_range.product (List.nodup_range.product List.nodup_range))).filter _

/-- all grid points used by the drawing, wire by wire -/
def pts : List (ℕ × ℕ) := F.vlist.flatMap F.wlist

theorem mem_pts (p : ℕ × ℕ) : p ∈ F.pts ↔ ∃ v, F.presV F.NN 0 v ∧ p ∈ F.wlist v := by
  unfold pts; rw [List.mem_flatMap]
  simp only [F.mem_vlist]

theorem pts_nodup : F.pts.Nodup := by
  unfold pts
  rw [List.nodup_flatMap]
  refine ⟨fun v hv => (F.wireOK_pres v ((F.mem_vlist v).1 hv)).2.2, ?_⟩
  refine (List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.1 F.vlist_nodup))
  intro a b ha hb hne
  show List.Disjoint (F.wlist a) (F.wlist b)
  rw [List.disjoint_left]
  intro p hpa hpb
  exact hne (F.wires_disjoint a b ((F.mem_vlist a).1 ha) ((F.mem_vlist b).1 hb) p hpa hpb)


/-! ### the graph on `Fin N` -/

abbrev NV : ℕ := F.pts.length

noncomputable def psiS (a : WP F.flen) : {p // p ∈ F.pts} :=
  ⟨F.psi a, (F.mem_pts _).2 ⟨a.1.1, a.1.2, F.psi_mem a⟩⟩

theorem psiS_bij : Function.Bijective F.psiS := by
  constructor
  · intro a b h
    exact F.psi_inj (congrArg Subtype.val h)
  · rintro ⟨p, hp⟩
    obtain ⟨v, hv, hpv⟩ := (F.mem_pts p).1 hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hpv
    exact ⟨⟨⟨v, hv⟩, ⟨j, hj⟩⟩, rfl⟩

/-- vertex `i` of the graph is the `i`-th grid point of `pts` -/
noncomputable def eqv : WP F.flen ≃ Fin F.NV :=
  (Equiv.ofBijective F.psiS F.psiS_bij).trans (List.Nodup.getEquiv F.pts F.pts_nodup).symm

theorem psi_eqv_symm (i : Fin F.NV) : F.psi (F.eqv.symm i) = F.pts[i.val]'i.isLt := by
  have h1 : F.psiS (F.eqv.symm i) = (List.Nodup.getEquiv F.pts F.pts_nodup) i := by
    simp only [eqv, Equiv.symm_trans_apply, Equiv.symm_symm]
    exact Equiv.ofBijective_apply_symm_apply _ _ _
  have h2 := congrArg Subtype.val h1
  exact h2.trans rfl

/-- the output graph of the reduction -/
noncomputable def outG : SimpleGraph (Fin F.NV) := F.FG.comap F.eqv.symm

noncomputable def outIso : F.outG ≃g F.FG := ⟨F.eqv.symm, Iff.rfl⟩

theorem outG_planar : RobertsonSeymour1986.GM5.IsPlanar F.outG :=
  RobertsonSeymour1986.GM5.isPlanar_of_embedding F.FG_planar F.outIso.toHom F.outIso.injective

theorem sat_iff_outG : F.Sat ↔ ∃ (a : Fin F.NV) (p : F.outG.Walk a a), p.IsHamiltonianCycle := by
  classical
  rw [F.sat_iff_FG]
  constructor
  · rintro ⟨a, p, hp⟩
    refine ⟨F.outIso.symm a, p.map F.outIso.symm.toHom, ?_⟩
    exact hp.map F.outIso.symm.bijective
  · rintro ⟨a, p, hp⟩
    refine ⟨F.outIso a, p.map F.outIso.toHom, ?_⟩
    exact hp.map F.outIso.bijective

end PCNF
end PlanarHC


/-- marker for part 4 of the planar Hamiltonian cycle reduction -/
def PlanarHC_part4 : Unit := ()


