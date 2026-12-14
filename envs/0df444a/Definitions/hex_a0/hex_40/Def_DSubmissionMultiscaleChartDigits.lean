-- Prove2me | Definitions.hex_a0.hex_40.Def_DSubmissionMultiscaleChartDigits
-- name    : DSubmissionMultiscaleChartDigits
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:51:58.277976+00:00
-- url     : https://prove2.me/theorems/a0400fde-7d42-5cb7-aeeb-51a4238357fb
-- title:
--   D module Submission.Multiscale.ChartDigits
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_b3.hex_c3.Def_DSubmissionMultiscalePlanBoundary2
import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2
import Definitions.hex_e1.hex_7e.Def_DSubmissionMultiscaleTransport
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit false

/-! # Column tables of the plan charts in ℕ arithmetic

Every chart of `boundaryPlan` is a `ColumnChart.chart e s`, and the planner writes it as
`liftColumns (ColumnChart.digits e s) f` (`ColumnChart.liftColumns_digits`). This file
gives the one-column table `digits e s` (`2^{2H}` entries, `H = m + auxDim`) as a
`Tape.tab` of a function built only from ℕ arithmetic: bits `w / 2^b % 2`, finite sums
over `range`, `% 2`, comparisons and numeric parameters.

## Chart kinds used in `boundaryPlan` (PlanBoundary / PlanRects / ChargedBits / RectangleBits)
1. `chirpChart` (chirp phases, twice per plan): `chart (Equiv.refl _) (auxChirpCol ∘ colSplit)`.
   Here: `chirpChart_tape` (also `PlannerPoC.digits_chirp`).
2. `idChart` (`chartOf none`, `src/dstRouteOf none`): `chart (Equiv.refl _) 0`. Here: `idChart_tape`.
3. `chartOf (srcHalvesOf σ v)` / `chartOf (dstHalvesOf σ w)` = `endpointChart EL ER`:
   `chart (colMap (pairEquiv EL.chart ER.chart …)) 0`, with the halves
   * `Rect.srcHalf` (false/true) of a `SrcData` (key with `D ≠ univ`),
   * `Rect.dstHalf` (false/true) of a `DstData`,
   * `PlainRect.srcHalf` / `PlainRect.dstHalf` of a `PlainData` (`D = univ`).
   Here: `chartOf_src_tape`, `chartOf_dst_tape`, `chartOf_plainSrc_tape`, `chartOf_plainDst_tape`.
4. `srcRouteOf` / `dstRouteOf` (some) = `srcRoute` / `dstRoute`: `chart (colMap (ofBijective
   srcRoutePair/dstRoutePair)) (routeSignCol ∘ colSplit)`.
5. charged `dstChart hL w j`: `chart (colMap (ofBijective chargedDstCol)) (chirpCol j ∘ colSplit)`.
6. charged `srcChartInv v j`: `chart e.symm ((chirpCol j ∘ colSplit) ∘ e.symm)` with
   `e = colMap (ofBijective chargedSrcCol)`.

## Endpoint halves (kind 3)
For every half used by the plan the aux chart `E.e` keeps the out axes (`i ≥ L-1`) and acts
on the inside axes `[0, L-1)` by an `(L-1)×(L-1)` matrix over `F₂` that depends only on
`p₀`, the frame kind (`isDual`), the rectangle kind (plain/src/dst), the mask of `D`,
the pivot `pt` and the order `pos` (not on the labels, the letter widths or the banks):
with `posK k = k` for `k < p₀` and `k+1` otherwise, the frame row at an inside symbol
`(p, u_p)` is `frow p k = [posK k = p] + (isDual ? 1 : [p = p₀])`, and
* plain: row `i` is `frow (pos i)`,
* src (`Chart.src I t`): row `i` is `frow (pos i) + frow pt` if `pos i ∉ D` and `pos i ≠ pt`,
  else `frow (pos i)`,
* dst (`Chart.dst I t`): row `i` is `Σ_{q ∉ D} frow q` if `pos i = pt`, else `frow (pos i)`.
The query bits are kept. `endNat` evaluates the column word bit by bit
(cost `O(H + L²)` per entry).

## Inverse charts (kind 6)
`digits e.symm (s ∘ e.symm)` is the `sow` of the forward table: entry `w` of the forward
table is written at its image address (`digits_symm_sow`). On the RAM: tabulate the
forward map once (`2^{2H}` entries) and scatter it; never search.

## Charged charts (kinds 5, 6)
`chargedSrcNat` / `chargedDstNat` evaluate the column maps bit by bit (`encBit`): a query bit
`k ≠ j` is kept; query bit `j` and aux bit `i` read the frame image at the symbol
`symEnc⁻¹` of the slot (`(p₀,0)`, `(posK i, 0)` for inside axes, and for out axes the position
`outPos` found by a sum over positions and the letter `symLet`). The frame image at a symbol
(`frmNat`) is `b·[u_P = l]` plus the inside row `frow` if `l = u_P`, else the out coordinate of
`(P, l ⊕ u_P)`. Signs: `chirpNat`. Theorems `dstChart_tape`, `srcChartInv_tape`.

## Route charts (kind 4)
`routeSrcNat` / `routeDstNat` use `encBitK` with the route vector `kap` of each half, and
`routeSignNat` the route signs. For every half the route data come from per-axis tables
(`kapK`, `sigK`): picks `pk`, anchor bits `g` (`A (ind u)` at `τ k`), functional bits `h`
(`ψ (e_{τ k})`), the star and the inverse `tinvN` of `τ`. They are `srcKap/srcSig`,
`dstKap/dstSig`, `plainKap/plainSig`. Blue bits enter through `bl`, given by
`colourNat` (`blueOf_iff`). Theorems `srcRouteOf_src_tape`, `dstRouteOf_dst_tape`,
`srcRouteOf_plain_tape`, `dstRouteOf_plain_tape`, `src/dstRouteOf_none`.

## Numeric parameters
`dm`: the mask of `D` (`q ∈ D ↔ wbit dm q = 1`). `pt`, `ps`: the pivot and the star. `pos`: the order
(`srcPos σ` / `dstPos σ` / `plainPos`). `rr p = r p`, `oo p = outOffset p`. `vl p`: letter codes
of the label. `fc`, `fl`: form codes and flips of `keyColouring σ`. All hypotheses relating them to
the Lean objects are pointwise equalities over `Fin L` or `Fin (L-1)`.
Per-entry cost: `O(H·(H + L + max r))` word operations. There are `2H` output bits. Each bit
costs a sum over at most `a` axes (`kapK`, star case), over `L` positions (`outPos`), or over
`r` letter bits (`xorN`). The tables are computed naively per entry; there is no search.
-/

namespace Multiscale.ChartDigits
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open Multiscale.Transport Multiscale.EndpointChart
noncomputable section

/-! ## Bits of numbers -/

/-- Bit `b` of `w`. -/
def wbit (w b : ℕ) : ℕ := w / 2 ^ b % 2

theorem wbit_lt (w b : ℕ) : wbit w b < 2 := Nat.mod_lt _ (by norm_num)

/-- The word of a number. -/
abbrev wordOf (n w : ℕ) : Bits n := (bits n).atFin ⟨w % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩

theorem wordOf_val {n : ℕ} (w : ℕ) (hw : w < 2 ^ n) (b : Fin n) :
    ((wordOf n w) b).val = wbit w b.val := by
  rw [← bits_div, Layout.loc_atFin]
  simp only [wbit, Nat.mod_eq_of_lt hw]

theorem loc_eq {n : ℕ} (y : Bits n) (g : ℕ → ℕ) (h : ∀ b : Fin n, (y b).val = g b.val) :
    (bits n).loc y = ∑ b ∈ range n, g b * 2 ^ b := by
  rw [bits_loc, ← Fin.sum_univ_eq_sum_range (fun b => g b * 2 ^ b)]
  exact Finset.sum_congr rfl fun b _ => by rw [h b]

theorem val_natCast2 (n : ℕ) : ((n : F)).val = n % 2 := ZMod.val_natCast 2 n

/-- Value of a sum of products of numerals and bits. -/
theorem val_lin {ι : Type*} (t : Finset ι) (c : ι → ℕ) (x : ι → F) :
    (∑ k ∈ t, (c k : F) * x k).val = (∑ k ∈ t, c k * (x k).val) % 2 := by
  rw [ColumnChart.val_sum, Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ZMod.val_mul, val_natCast2, Nat.mod_mod]
  exact Nat.mod_mul_mod _ _ _

/-! ## Column halves -/

variable {m a : ℕ}

/-- The pair of halves of a column number. -/
abbrev inP (m a w : ℕ) : Pair m a := colSplit (wordOf (2 * (m + a)) w)

theorem inP_val (w : ℕ) (hw : w < 2 ^ (2 * (m + a))) (h : Bool) (ω : Fin m ⊕ Fin a) :
    (((if h then (inP m a w).2 else (inP m a w).1) ω)).val = wbit w (pos m a h ω).val := by
  cases h <;> exact wordOf_val w hw _

theorem colSplit_symm_pos (P : Pair m a) (h : Bool) (ω : Fin m ⊕ Fin a) :
    colSplit.symm P (pos m a h ω) = (if h then P.2 else P.1) ω := by
  have hP : splitFun (colSplit.symm P) = P := colSplit.apply_symm_apply P
  cases h
  · exact congrFun (congrArg Prod.fst hP) ω
  · exact congrFun (congrArg Prod.snd hP) ω

theorem pos_surj (b : Fin (2 * (m + a))) : ∃ h ω, pos m a h ω = b := by
  obtain ⟨b, hb⟩ := b
  by_cases h1 : b < m
  · exact ⟨false, .inl ⟨b, h1⟩, by simp [pos]⟩
  by_cases h2 : b < m + a
  · exact ⟨false, .inr ⟨b - m, by omega⟩, by simp [pos]; omega⟩
  by_cases h3 : b < m + a + m
  · exact ⟨true, .inl ⟨b - (m + a), by omega⟩, by simp [pos]; omega⟩
  · exact ⟨true, .inr ⟨b - (m + a) - m, by omega⟩, by simp [pos]; omega⟩

/-- The image of a column map, bit by bit. -/
theorem colImage_colMap (g : Pair m a ≃ Pair m a) (w : ℕ) (out : ℕ → ℕ)
    (hout : ∀ (h : Bool) (ω : Fin m ⊕ Fin a),
      ((if h then (g (inP m a w)).2 else (g (inP m a w)).1) ω).val = out (pos m a h ω).val) :
    ColumnChart.colImage (colMap g) w = ∑ b ∈ range (2 * (m + a)), out b * 2 ^ b := by
  unfold ColumnChart.colImage
  apply loc_eq
  intro b
  obtain ⟨h, ω, rfl⟩ := pos_surj b
  show (colSplit.symm (g (colSplit _)) (pos m a h ω)).val = _
  rw [colSplit_symm_pos]
  exact hout h ω

theorem colSign_split (s : Pair m a → F) (w : ℕ) :
    ColumnChart.colSign (s ∘ colSplit) w = (s (inP m a w)).val := rfl

/-- A column table from numeric entries. -/
theorem digits_eq_tab {n : ℕ} (e : Bits n ≃ Bits n) (s : Bits n → F) (g : ℕ → ℕ × ℕ)
    (hg : ∀ w < 2 ^ n, (ColumnChart.colImage e w, ColumnChart.colSign s w) = g w) :
    ColumnChart.digits e s = Tape.tab (2 ^ n) g := by
  refine Tape.ext_look (by simp [ColumnChart.digits_len]) (0, 0) fun w hw => ?_
  rw [ColumnChart.digits_len] at hw
  rw [ColumnChart.digits_look e s w hw, Tape.look_tab, if_pos hw, hg w hw]

/-! ## The identity chart -/

theorem idChart_tape (S : Shape) (m f : ℕ) :
    (S.idChart m f).tape = AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
      (Tape.tab (2 ^ (2 * (m + S.auxDim))) fun w => (w, 0)) f := by
  rw [Shape.idChart, ← ColumnChart.liftColumns_digits]
  congr 1
  refine digits_eq_tab _ _ _ fun w hw => ?_
  simp only [ColumnChart.colImage, ColumnChart.colSign, Equiv.refl_apply, Layout.loc_atFin,
    Nat.mod_eq_of_lt hw]
  rfl

/-! ## Endpoint halves: the inside matrices -/

/-- Position of the `k`-th inside axis (`p₀` skipped). -/
def posK (p0 k : ℕ) : ℕ := if k < p0 then k else k + 1

/-- Frame row at the inside symbol `(p, u_p)`: coefficient of inside axis `k`. -/
def frow (p0 : ℕ) (isDual : Bool) (p k : ℕ) : ℕ :=
  ((if posK p0 k = p then 1 else 0) + (if isDual then 1 else if p = p0 then 1 else 0)) % 2

/-- Plain halves (`A = id`). -/
def plainMat (p0 : ℕ) (isDual : Bool) (pos : ℕ → ℕ) (i k : ℕ) : ℕ := frow p0 isDual (pos i) k

/-- Source halves (`A = Chart.src I t`); `dm` is the mask of `D`. -/
def srcMat (p0 : ℕ) (isDual : Bool) (dm pt : ℕ) (pos : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if wbit dm (pos i) = 0 ∧ pos i ≠ pt then (frow p0 isDual (pos i) k + frow p0 isDual pt k) % 2
  else frow p0 isDual (pos i) k

/-- Destination halves (`A = Chart.dst I t`). -/
def dstMat (L p0 : ℕ) (isDual : Bool) (dm pt : ℕ) (pos : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if pos i = pt then (∑ q ∈ range L, if wbit dm q = 0 then frow p0 isDual q k else 0) % 2
  else frow p0 isDual (pos i) k

theorem cast_mod2 (n : ℕ) : (((n % 2 : ℕ)) : F) = (n : F) := ZMod.natCast_mod n 2

theorem frow_cast (p0 : ℕ) (isDual : Bool) (p k : ℕ) :
    (frow p0 isDual p k : F) =
      (if posK p0 k = p then 1 else 0) + (if isDual then 1 else if p = p0 then 1 else 0) := by
  unfold frow
  rw [cast_mod2]
  simp only [Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

variable (S : Shape) (hL : Odd S.L)

/-- The inside-slot numbering as an equivalence. -/
def inEquiv : Fin (S.L - 1) ≃ S.InSlot where
  toFun k := ⟨⟨posK S.p₀ k, by
      unfold posK; have := k.isLt; have := S.p₀.isLt; split_ifs <;> omega⟩, fun h => by
      have := congrArg Fin.val h; simp only [posK] at this; split_ifs at this <;> omega⟩
  invFun q := ⟨if q.1.val < S.p₀.val then q.1.val else q.1.val - 1, by
    have h1 := q.1.isLt; have h3 : q.1.val ≠ S.p₀.val := fun h => q.2 (Fin.ext h)
    split_ifs <;> omega⟩
  left_inv k := by
    apply Fin.ext; simp only [posK]; split_ifs <;> omega
  right_inv q := by
    apply Subtype.ext; apply Fin.ext
    have h3 : q.1.val ≠ S.p₀.val := fun h => q.2 (Fin.ext h)
    simp only [posK]; split_ifs <;> omega

theorem inEquiv_val (k : Fin (S.L - 1)) : ((inEquiv S k).1).val = posK S.p₀ k := rfl

theorem auxIndex_inEquiv (k : Fin (S.L - 1)) :
    S.auxIndex (.inr (inEquiv S k)) = ⟨k, S.lt_auxDim _ k.isLt⟩ := by
  apply Fin.ext
  rw [S.auxIndex_in]
  simp only [inEquiv, Equiv.coe_fn_mk, posK]
  split_ifs <;> omega

theorem slot_inside (u : S.Label) (isDual : Bool) (k : Fin (S.L - 1)) (p : Fin S.L) :
    S.slots u isDual (.inr (.inr (inEquiv S k))) ⟨p, u p⟩ = (frow S.p₀ isDual p k : F) := by
  rw [frow_cast]
  have hq : (inEquiv S k).1 = p ↔ posK S.p₀ k = p.val := by rw [Fin.ext_iff]; rfl
  have hp0 : S.p₀ = p ↔ p.val = S.p₀.val := by rw [Fin.ext_iff]; exact eq_comm
  cases isDual
  · show (S.unit ⟨(inEquiv S k).1, u _⟩ + S.unit ⟨S.p₀, u S.p₀⟩) ⟨p, u p⟩ = _
    simp only [Pi.add_apply, Shape.unit, eu, S.mk_eq_iff u, hq, hp0]
    simp
  · show (S.ind u + S.unit ⟨(inEquiv S k).1, u _⟩) ⟨p, u p⟩ = _
    simp only [Pi.add_apply, Shape.ind, Shape.unit, eu, S.mk_eq_iff u, hq]
    simp [add_comm]

/-- The aux image of a frame at an inside symbol. -/
theorem frm_inside_eq (u : S.Label) (isDual : Bool) (x : Space (Fin S.auxDim)) (p : Fin S.L) :
    S.frm hL u isDual (Sum.elim 0 x) ⟨p, u p⟩ =
      ∑ k : Fin (S.L - 1), (frow S.p₀ isDual p k : F) * x ⟨k, S.lt_auxDim _ k.isLt⟩ := by
  rw [S.frm_at_in hL u isDual x ⟨p, u p⟩ rfl, ← (inEquiv S).sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [auxIndex_inEquiv, slot_inside, mul_comm]

/-- A half whose aux chart keeps the out axes and acts by `M` on the inside axes. -/
def InsideMat (E : Half S.Sym S.auxDim) (M : ℕ → ℕ → ℕ) : Prop :=
  (∀ x (i : Fin S.auxDim), S.L - 1 ≤ i.val → E.e x i = x i) ∧
  ∀ x (i : Fin S.auxDim), i.val < S.L - 1 →
    E.e x i = ∑ k : Fin (S.L - 1), (M i.val k.val : F) * x ⟨k, S.lt_auxDim _ k.isLt⟩

theorem plainSrc_inside (R : S.PlainRect) (isDual : Bool) (ps : Fin S.L) (O : S.Order ps)
    (pos : ℕ → ℕ) (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val) :
    InsideMat S (R.srcHalf hL isDual ps O) (plainMat S.p₀ isDual pos) := by
  refine ⟨fun x i hi => R.src_e_out hL isDual ps O x i hi, fun x i hi => ?_⟩
  show S.frm hL R.v isDual (Sum.elim 0 x) (S.tauOf R.v O.pos i) = _
  rw [S.tauOf_lt R.v O.pos i hi, frm_inside_eq, hpos]
  rfl

theorem plainDst_inside (R : S.PlainRect) (isDual : Bool) (ps : Fin S.L) (O : S.Order ps)
    (pos : ℕ → ℕ) (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val) :
    InsideMat S (R.dstHalf hL isDual ps O) (plainMat S.p₀ isDual pos) := by
  refine ⟨fun x i hi => R.dst_e_out hL isDual ps O x i hi, fun x i hi => ?_⟩
  show S.frm hL R.w isDual (Sum.elim 0 x) (S.tauOf R.w O.pos i) = _
  rw [S.tauOf_lt R.w O.pos i hi, frm_inside_eq, hpos]
  rfl

theorem notMem_iff (D : Finset (Fin S.L)) (dm : ℕ) (hD : ∀ q : Fin S.L, q ∈ D ↔ wbit dm q.val = 1)
    (q : Fin S.L) : q ∉ D ↔ wbit dm q.val = 0 := by
  rw [hD]; have := wbit_lt dm q.val; omega

theorem rectSrc_inside (R : S.Rect) (isDual : Bool) (ps : Fin S.L) (hps : ps ≠ R.pt)
    (O : S.Order ps) (hO : ∀ h : 0 < S.L - 1, O.pos ⟨0, h⟩ = R.pt)
    (dm pt : ℕ) (pos : ℕ → ℕ) (hD : ∀ q : Fin S.L, q ∈ R.D ↔ wbit dm q.val = 1)
    (hpt : R.pt.val = pt) (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val) :
    InsideMat S (R.srcHalf hL isDual ps hps O hO) (srcMat S.p₀ isDual dm pt pos) := by
  refine ⟨fun x i hi => R.src_e_out hL isDual ps hps O hO x i hi, fun x i hi => ?_⟩
  show Chart.src R.I R.t (S.frm hL R.v isDual (Sum.elim 0 x)) (S.tauOf R.v O.pos i) = _
  rw [S.tauOf_lt R.v O.pos i hi]
  have hP := hpos ⟨i.val, hi⟩
  simp only at hP
  set P := O.pos ⟨i.val, hi⟩
  have hI : (⟨P, R.v P⟩ : S.Sym) ∈ R.I ↔ P ∉ R.D := by simp [Shape.Rect.I]
  have ht : (⟨P, R.v P⟩ : S.Sym) = R.t ↔ P = R.pt := S.mk_eq_iff R.v
  have hc : (wbit dm (pos i) = 0 ∧ pos i ≠ pt) ↔ (P ∉ R.D ∧ P ≠ R.pt) := by
    simp only [notMem_iff S R.D dm hD P, Ne, Fin.ext_iff, hP, hpt]
  unfold Chart.src
  by_cases h : P ∉ R.D ∧ P ≠ R.pt
  · rw [if_pos ⟨hI.2 h.1, fun e => h.2 (ht.1 e)⟩]
    show _ + S.frm hL R.v isDual (Sum.elim 0 x) ⟨R.pt, R.v R.pt⟩ = _
    rw [frm_inside_eq, frm_inside_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [srcMat, if_pos (hc.2 h), cast_mod2, Nat.cast_add, hP, hpt]
    ring
  · rw [if_neg (fun h' => h ⟨hI.1 h'.1, fun e => h'.2 (ht.2 e)⟩), frm_inside_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [srcMat, if_neg (fun h' => h (hc.1 h')), hP]

theorem rectDst_inside (R : S.Rect) (isDual : Bool) (O : S.Order R.pt)
    (hO : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O.pos k ∉ R.D)
    (dm pt : ℕ) (pos : ℕ → ℕ) (hD : ∀ q : Fin S.L, q ∈ R.D ↔ wbit dm q.val = 1)
    (hpt : R.pt.val = pt) (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val) :
    InsideMat S (R.dstHalf hL isDual O hO) (dstMat S.L S.p₀ isDual dm pt pos) := by
  refine ⟨fun x i hi => R.dst_e_out hL isDual O hO x i hi, fun x i hi => ?_⟩
  show Chart.dst R.I R.t (S.frm hL R.w isDual (Sum.elim 0 x)) (S.tauOf R.w O.pos i) = _
  rw [S.tauOf_lt R.w O.pos i hi]
  have hP := hpos ⟨i.val, hi⟩
  simp only at hP
  set P := O.pos ⟨i.val, hi⟩
  have htw : R.t = ⟨R.pt, R.w R.pt⟩ := by unfold Shape.Rect.t; rw [R.agree R.pt R.hpt]
  have ht : (⟨P, R.w P⟩ : S.Sym) = R.t ↔ P = R.pt := by rw [htw]; exact S.mk_eq_iff R.w
  have hc : pos i = pt ↔ P = R.pt := by rw [← hP, ← hpt, Fin.ext_iff]
  unfold Chart.dst
  by_cases h : P = R.pt
  · rw [if_pos (ht.2 h)]
    have hIeq : R.I = (univ.filter (fun q => q ∉ R.D)).image (fun q => (⟨q, R.w q⟩ : S.Sym)) := by
      ext ⟨q, l⟩
      simp only [Shape.Rect.I, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hq, hl⟩; exact ⟨q, hq, by rw [R.agree q hq, hl]⟩
      · rintro ⟨q', hq', he⟩
        cases he
        exact ⟨hq', (R.agree _ hq').symm⟩
    rw [hIeq, Finset.sum_image (fun q _ q' _ e => (S.mk_eq_iff R.w).1 e)]
    simp_rw [frm_inside_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [dstMat, if_pos (hc.2 h), cast_mod2, Nat.cast_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun q => (((if wbit dm q = 0 then frow S.p₀ isDual q k else 0) : ℕ) : F)),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q ∈ R.D
    · have : wbit dm q.val ≠ 0 := fun e => (notMem_iff S R.D dm hD q).2 e hq
      simp [hq, this]
    · have : wbit dm q.val = 0 := (notMem_iff S R.D dm hD q).1 hq
      simp [hq, this]
  · rw [if_neg (fun e => h (ht.1 e)), frm_inside_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dstMat, if_neg (fun e => h (hc.1 e)), hP]

/-! ## Endpoint charts: the column table -/

/-- Bit `c` of the image of one half (offset `o` in the column word). -/
def halfBit (m L : ℕ) (M : ℕ → ℕ → ℕ) (w o c : ℕ) : ℕ :=
  if c < m then wbit w (o + c)
  else if c < m + (L - 1) then (∑ k ∈ range (L - 1), M (c - m) k * wbit w (o + m + k)) % 2
  else wbit w (o + c)

/-- Image address of column word `w` under an endpoint chart with inside matrices `ML, MR`. -/
def endNat (m a L : ℕ) (ML MR : ℕ → ℕ → ℕ) (w : ℕ) : ℕ :=
  ∑ b ∈ range (2 * (m + a)),
    (if b < m + a then halfBit m L ML w 0 b else halfBit m L MR w (m + a) (b - (m + a))) * 2 ^ b

/-- The endpoint column table. -/
def endTab (m a L : ℕ) (ML MR : ℕ → ℕ → ℕ) : Tape (ℕ × ℕ) :=
  Tape.tab (2 ^ (2 * (m + a))) fun w => (endNat m a L ML MR w, 0)

variable {S}

theorem pos_false_inl {m a : ℕ} (k : Fin m) : (pos m a false (.inl k)).val = k.val := by simp [pos]
theorem pos_false_inr {m a : ℕ} (i : Fin a) : (pos m a false (.inr i)).val = m + i.val := by simp [pos]

theorem half_bit {m : ℕ} (E : Half S.Sym S.auxDim) (M : ℕ → ℕ → ℕ) (hM : InsideMat S E M)
    (ζ : Half.Phys m S.auxDim) (w o : ℕ)
    (hζ : ∀ ω, (ζ ω).val = wbit w (o + (pos m S.auxDim false ω).val)) (ω : Fin m ⊕ Fin S.auxDim) :
    ((E.chart ζ) ω).val = halfBit m S.L M w o (pos m S.auxDim false ω).val := by
  rcases ω with k | i
  · show (ζ (.inl k)).val = _
    rw [hζ, pos_false_inl]
    unfold halfBit
    rw [if_pos k.isLt]
  · show (E.e (fun i => ζ (.inr i)) i).val = _
    have h1 : ¬ m + i.val < m := by omega
    rw [pos_false_inr]
    by_cases hi : i.val < S.L - 1
    · have h2 : m + i.val < m + (S.L - 1) := by omega
      rw [hM.2 _ i hi, val_lin]
      have hs : ∑ k : Fin (S.L - 1), M i.val k.val * (ζ (.inr ⟨k, S.lt_auxDim _ k.isLt⟩)).val =
          ∑ k ∈ range (S.L - 1), M i.val k * wbit w (o + m + k) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => M i.val k * wbit w (o + m + k))]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hζ, pos_false_inr, Nat.add_assoc]
      rw [hs]
      unfold halfBit
      rw [if_neg h1, if_pos h2, Nat.add_sub_cancel_left]
    · have h2 : ¬ m + i.val < m + (S.L - 1) := by omega
      rw [hM.1 _ i (by omega), hζ, pos_false_inr]
      unfold halfBit
      rw [if_neg h1, if_neg h2]

theorem pos_true {m a : ℕ} (ω : Fin m ⊕ Fin a) :
    (pos m a true ω).val = m + a + (pos m a false ω).val := by
  rcases ω with k | i
  · simp [pos]; omega
  · simp [pos]; omega

theorem pos_false_lt {m a : ℕ} (ω : Fin m ⊕ Fin a) : (pos m a false ω).val < m + a := by
  rcases ω with k | i
  · simp [pos]; omega
  · simp [pos]

/-- The column table of an endpoint chart. -/
theorem endpoint_digits {m : ℕ} (EL ER : Half S.Sym S.auxDim) (ML MR : ℕ → ℕ → ℕ)
    (hML : InsideMat S EL ML) (hMR : InsideMat S ER MR) (bL : Function.Bijective (EL.chart (m := m)))
    (bR : Function.Bijective (ER.chart (m := m))) :
    ColumnChart.digits (colMap (RectangleBits.pairEquiv EL.chart ER.chart bL bR)) (fun _ => 0) =
      endTab m S.auxDim S.L ML MR := by
  refine digits_eq_tab _ _ _ fun w hw => ?_
  refine Prod.ext ?_ rfl
  refine colImage_colMap _ w _ fun h ω => ?_
  cases h
  · have := half_bit EL ML hML (inP m S.auxDim w).1 w 0 (fun ω => by
      rw [Nat.zero_add]; exact inP_val (m := m) (a := S.auxDim) w hw false ω) ω
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [if_pos (pos_false_lt ω)]
    exact this
  · have := half_bit ER MR hMR (inP m S.auxDim w).2 w (m + S.auxDim) (fun ω => by
      rw [← pos_true]; exact inP_val (m := m) (a := S.auxDim) w hw true ω) ω
    simp only [↓reduceIte]
    rw [pos_true, if_neg (by omega), Nat.add_sub_cancel_left]
    exact this

/-! ## Endpoint charts of the plan -/

/-- The identity column table. -/
def idTab (n : ℕ) : Tape (ℕ × ℕ) := Tape.tab (2 ^ n) fun w => (w, 0)

variable {m f : ℕ}

theorem chartOf_none : (S.chartOf m f none).tape =
    AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns (idTab (2 * (m + S.auxDim))) f :=
  idChart_tape S m f

theorem srcData_tape (x : Shape.SrcData S) (dm pt : ℕ) (pos : ℕ → ℕ)
    (hD : ∀ q : Fin S.L, q ∈ x.R.D ↔ wbit dm q.val = 1) (hpt : x.R.pt.val = pt)
    (hpos : ∀ k : Fin (S.L - 1), (x.O.pos k).val = pos k.val) :
    (RectangleBits.endpointChart (m := m) (f := f) x.halves.1 x.halves.2).tape =
      AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
        (endTab m S.auxDim S.L (srcMat S.p₀ false dm pt pos) (srcMat S.p₀ true dm pt pos)) f := by
  unfold RectangleBits.endpointChart
  rw [← ColumnChart.liftColumns_digits]
  congr 1
  exact endpoint_digits _ _ _ _
    (rectSrc_inside S x.hL x.R false x.ps x.hps x.O x.hO dm pt pos hD hpt hpos)
    (rectSrc_inside S x.hL x.R true x.ps x.hps x.O x.hO dm pt pos hD hpt hpos) _ _

theorem dstData_tape (x : Shape.DstData S) (dm pt : ℕ) (pos : ℕ → ℕ)
    (hD : ∀ q : Fin S.L, q ∈ x.R.D ↔ wbit dm q.val = 1) (hpt : x.R.pt.val = pt)
    (hpos : ∀ k : Fin (S.L - 1), (x.O.pos k).val = pos k.val) :
    (RectangleBits.endpointChart (m := m) (f := f) x.halves.1 x.halves.2).tape =
      AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
        (endTab m S.auxDim S.L (dstMat S.L S.p₀ false dm pt pos) (dstMat S.L S.p₀ true dm pt pos)) f := by
  unfold RectangleBits.endpointChart
  rw [← ColumnChart.liftColumns_digits]
  congr 1
  exact endpoint_digits _ _ _ _
    (rectDst_inside S x.hL x.R false x.O x.hO dm pt pos hD hpt hpos)
    (rectDst_inside S x.hL x.R true x.O x.hO dm pt pos hD hpt hpos) _ _

theorem plainSrc_tape (x : Shape.PlainData S) (pos : ℕ → ℕ)
    (hpos : ∀ k : Fin (S.L - 1), (x.O.pos k).val = pos k.val) :
    (RectangleBits.endpointChart (m := m) (f := f) x.srcHalves.1 x.srcHalves.2).tape =
      AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
        (endTab m S.auxDim S.L (plainMat S.p₀ false pos) (plainMat S.p₀ true pos)) f := by
  unfold RectangleBits.endpointChart
  rw [← ColumnChart.liftColumns_digits]
  congr 1
  exact endpoint_digits _ _ _ _
    (plainSrc_inside S x.hL x.R false x.ps x.O pos hpos)
    (plainSrc_inside S x.hL x.R true x.ps x.O pos hpos) _ _

theorem plainDst_tape (x : Shape.PlainData S) (pos : ℕ → ℕ)
    (hpos : ∀ k : Fin (S.L - 1), (x.O.pos k).val = pos k.val) :
    (RectangleBits.endpointChart (m := m) (f := f) x.dstHalves.1 x.dstHalves.2).tape =
      AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
        (endTab m S.auxDim S.L (plainMat S.p₀ false pos) (plainMat S.p₀ true pos)) f := by
  unfold RectangleBits.endpointChart
  rw [← ColumnChart.liftColumns_digits]
  congr 1
  exact endpoint_digits _ _ _ _
    (plainDst_inside S x.hL x.R false x.ps x.O pos hpos)
    (plainDst_inside S x.hL x.R true x.ps x.O pos hpos) _ _

variable (B : S.Banks) (σ : S.Key)

/-- Source endpoint chart of a key with `D ≠ univ`: `dm` is the mask of `D`, `pt` the pivot,
`pos` the source order `srcPos σ`. -/
theorem chartOf_src_tape (v : S.Label) (hU : σ.D ≠ univ) (h : ∃ x : Shape.SrcData S, S.SrcFits B σ v x)
    (dm pt : ℕ) (pos : ℕ → ℕ) (hD : ∀ q : Fin S.L, q ∈ σ.D ↔ wbit dm q.val = 1)
    (hpt : (S.ptOf σ).val = pt) (hpos : ∀ k : Fin (S.L - 1), (S.srcPos σ k).val = pos k.val) :
    (S.chartOf m f (S.srcHalvesOf B σ v)).tape =
      AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
        (endTab m S.auxDim S.L (srcMat S.p₀ false dm pt pos) (srcMat S.p₀ true dm pt pos)) f := by
  obtain ⟨-, hD', hpt', -, -, hO'⟩ := Classical.choose_spec h
  unfold Shape.srcHalvesOf
  rw [if_neg hU, dif_pos h]
  exact srcData_tape (Classical.choose h) dm pt pos (by rw [hD']; exact hD) (by rw [hpt']; exact hpt)
    (by rw [hO']; exact hpos)

/-- Destination endpoint chart of a key with `D ≠ univ`; `pos` is `dstPos σ`. -/
theorem chartOf_dst_tape (w : S.Label) (hU : σ.D ≠ univ) (h : ∃ x : Shape.DstData S, S.DstFits B σ w x)
    (dm pt : ℕ) (pos : ℕ → ℕ) (hD : ∀ q : Fin S.L, q ∈ σ.D ↔ wbit dm q.val = 1)
    (hpt : (S.ptOf σ).val = pt) (hpos : ∀ k : Fin (S.L - 1), (S.dstPos σ k).val = pos k.val) :
    (S.chartOf m f (S.dstHalvesOf B σ w)).tape =
      AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
        (endTab m S.auxDim S.L (dstMat S.L S.p₀ false dm pt pos) (dstMat S.L S.p₀ true dm pt pos)) f := by
  obtain ⟨-, hD', hpt', -, -, hO'⟩ := Classical.choose_spec h
  unfold Shape.dstHalvesOf
  rw [if_neg hU, dif_pos h]
  exact dstData_tape (Classical.choose h) dm pt pos (by rw [hD']; exact hD) (by rw [hpt']; exact hpt)
    (by rw [hO']; exact hpos)

/-- Plain source endpoint chart (`D = univ`); `pos` is `plainPos`. -/
theorem chartOf_plainSrc_tape (v : S.Label) (hU : σ.D = univ)
    (h : ∃ x : Shape.PlainData S, S.PlainSrcFits B σ v x) (pos : ℕ → ℕ)
    (hpos : ∀ k : Fin (S.L - 1), (S.plainPos k).val = pos k.val) :
    (S.chartOf m f (S.srcHalvesOf B σ v)).tape =
      AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
        (endTab m S.auxDim S.L (plainMat S.p₀ false pos) (plainMat S.p₀ true pos)) f := by
  obtain ⟨-, -, -, hO'⟩ := Classical.choose_spec h
  unfold Shape.srcHalvesOf
  rw [if_pos hU, dif_pos h]
  exact plainSrc_tape (Classical.choose h) pos (by rw [hO']; exact hpos)

theorem chartOf_plainDst_tape (w : S.Label) (hU : σ.D = univ)
    (h : ∃ x : Shape.PlainData S, S.PlainDstFits B σ w x) (pos : ℕ → ℕ)
    (hpos : ∀ k : Fin (S.L - 1), (S.plainPos k).val = pos k.val) :
    (S.chartOf m f (S.dstHalvesOf B σ w)).tape =
      AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
        (endTab m S.auxDim S.L (plainMat S.p₀ false pos) (plainMat S.p₀ true pos)) f := by
  obtain ⟨-, -, -, hO'⟩ := Classical.choose_spec h
  unfold Shape.dstHalvesOf
  rw [if_pos hU, dif_pos h]
  exact plainDst_tape (Classical.choose h) pos (by rw [hO']; exact hpos)

/-- Endpoint halves that do not exist (not a red source / blue destination) give the identity. -/
theorem chartOf_src_none (v : S.Label)
    (h : if σ.D = univ then ¬ ∃ x : Shape.PlainData S, S.PlainSrcFits B σ v x
      else ¬ ∃ x : Shape.SrcData S, S.SrcFits B σ v x) :
    (S.chartOf m f (S.srcHalvesOf B σ v)).tape =
      AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns (idTab (2 * (m + S.auxDim))) f := by
  unfold Shape.srcHalvesOf
  by_cases hU : σ.D = univ
  · rw [if_pos hU] at h; rw [if_pos hU, dif_neg h]; exact chartOf_none
  · rw [if_neg hU] at h; rw [if_neg hU, dif_neg h]; exact chartOf_none

theorem chartOf_dst_none (w : S.Label)
    (h : if σ.D = univ then ¬ ∃ x : Shape.PlainData S, S.PlainDstFits B σ w x
      else ¬ ∃ x : Shape.DstData S, S.DstFits B σ w x) :
    (S.chartOf m f (S.dstHalvesOf B σ w)).tape =
      AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns (idTab (2 * (m + S.auxDim))) f := by
  unfold Shape.dstHalvesOf
  by_cases hU : σ.D = univ
  · rw [if_pos hU] at h; rw [if_pos hU, dif_neg h]; exact chartOf_none
  · rw [if_neg hU] at h; rw [if_neg hU, dif_neg h]; exact chartOf_none

/-! ## Inverse charts as a scatter of the forward table -/

theorem wordOf_loc {n : ℕ} (y : Bits n) : wordOf n ((bits n).loc y) = y := by
  apply (bits n).inj
  rw [Layout.loc_atFin]
  exact Nat.mod_eq_of_lt ((bits n).bd y)

theorem colImage_lt {n : ℕ} (e : Bits n ≃ Bits n) (w : ℕ) : ColumnChart.colImage e w < 2 ^ n :=
  (bits n).bd _

theorem colImage_symm {n : ℕ} (e : Bits n ≃ Bits n) (w : ℕ) (hw : w < 2 ^ n) :
    ColumnChart.colImage e (ColumnChart.colImage e.symm w) = w := by
  show (bits n).loc (e (wordOf n ((bits n).loc (e.symm (wordOf n w))))) = w
  rw [wordOf_loc, Equiv.apply_symm_apply, Layout.loc_atFin]
  exact Nat.mod_eq_of_lt hw

theorem colImage_inj {n : ℕ} (e : Bits n ≃ Bits n) (w w' : ℕ) (hw : w < 2 ^ n) (hw' : w' < 2 ^ n)
    (h : ColumnChart.colImage e w = ColumnChart.colImage e w') : w = w' := by
  have h1 := e.injective ((bits n).inj h)
  have h2 := congrArg (bits n).loc h1
  simp only [Layout.loc_atFin] at h2
  rwa [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hw'] at h2

/-- The table of an inverse chart is the forward table scattered to its image addresses. -/
theorem digits_symm_sow {n : ℕ} (e : Bits n ≃ Bits n) (s : Bits n → F) :
    ColumnChart.digits e.symm (s ∘ e.symm) =
      Tape.sow (2 ^ n) (2 ^ n) (0, 0) fun w =>
        (ColumnChart.colImage e w, (w, ColumnChart.colSign s w)) := by
  refine Tape.ext_look (by simp [ColumnChart.digits_len]) (0, 0) fun w' hw' => ?_
  rw [ColumnChart.digits_len] at hw'
  rw [ColumnChart.digits_look _ _ w' hw']
  have hw := colImage_lt e.symm w'
  rw [Tape.sow_look_written hw' hw (colImage_symm e w' hw') (fun t h1 h2 he => by
    have := colImage_inj e t _ h2 hw (he.trans (colImage_symm e w' hw').symm); omega)]
  refine Prod.ext rfl ?_
  show (s (e.symm (wordOf n w'))).val = (s (wordOf n ((bits n).loc (e.symm (wordOf n w'))))).val
  rw [wordOf_loc]

theorem sow_congr {α : Type} (len count : ℕ) (z : α) (g g' : ℕ → ℕ × α)
    (h : ∀ i < count, g i = g' i) : Tape.sow len count z g = Tape.sow len count z g' := by
  induction count with
  | zero => rfl
  | succ c ih =>
    show (Tape.sow len c z g).set (g c).1 (g c).2 = (Tape.sow len c z g').set (g' c).1 (g' c).2
    rw [ih (fun i hi => h i (by omega)), h c (by omega)]

/-! ## Frames at any symbol -/

/-- Bitwise sum of two `r`-bit numbers. -/
def xorN (r x y : ℕ) : ℕ := ∑ b ∈ range r, ((wbit x b + wbit y b) % 2) * 2 ^ b

theorem loc_add {r : ℕ} (x y : Bits r) :
    (bits r).loc (x + y) = xorN r ((bits r).loc x) ((bits r).loc y) := by
  apply loc_eq
  intro b
  rw [Pi.add_apply, ZMod.val_add, ← bits_div, ← bits_div]
  rfl

theorem loc_zero (r : ℕ) : (bits r).loc (0 : Bits r) = 0 := by
  simp [bits_loc]

variable (S) in
theorem frm_eu (u : S.Label) (isDual : Bool) : S.frm hL u isDual (eu (.inl ())) = S.ind u := by
  have key : ∀ sl : S.Label → S.Act → Space S.Sym,
      S.frameMap S.auxIndex sl u (eu (.inl ())) = sl u (.inl ()) := by
    intro sl
    rw [S.frameMap_apply, Fintype.sum_sum_type]
    simp [Shape.actEquiv, eu]
  cases isDual
  · exact key S.primalSlot
  · exact key S.dualSlot

variable (S) in
theorem frm_act (u : S.Label) (isDual : Bool) {m : ℕ} (j : Fin m) (ζ : Half.Phys m S.auxDim) :
    S.frm hL u isDual (Half.act j ζ) =
      ζ (.inl j) • S.ind u + S.frm hL u isDual (Sum.elim 0 (fun i => ζ (.inr i))) := by
  have hsplit : Half.act j ζ = ζ (.inl j) • eu (.inl ()) +
      (Sum.elim (0 : Unit → F) (fun i => ζ (.inr i)) : Space (Unit ⊕ Fin S.auxDim)) := by
    funext c; rcases c with _ | i <;> simp [Half.act, eu]
  rw [hsplit, map_add, map_smul, frm_eu]

variable (S) in
/-- The aux image of a frame at any symbol `(p, l)`. -/
theorem frm_sym (u : S.Label) (isDual : Bool) (x : Space (Fin S.auxDim)) (p : Fin S.L) (l : S.Letter p) :
    S.frm hL u isDual (Sum.elim 0 x) ⟨p, l⟩ =
      if h : l = u p then ∑ k : Fin (S.L - 1), (frow S.p₀ isDual p k : F) * x ⟨k, S.lt_auxDim _ k.isLt⟩
      else x (S.auxIndex (.inl ⟨p, ⟨l + u p, fun e => h (S.eq_of_add_eq_zero' e)⟩⟩)) := by
  by_cases h : l = u p
  · rw [dif_pos h]; subst h; exact frm_inside_eq S hL _ isDual x p
  · rw [dif_neg h]
    have e : (⟨p, l⟩ : S.Sym) = ⟨p, u p + (l + u p)⟩ := by rw [S.char2]
    rw [e]
    exact S.frm_at_out hL u isDual x (l + u p) _

/-! ## Symbols of the axes -/

/-- Position of the out slot holding out-axis number `i'` (counted from `L - 1`). -/
def outPos (L : ℕ) (rr oo : ℕ → ℕ) (i' : ℕ) : ℕ :=
  ∑ p ∈ range L, if oo p ≤ i' ∧ i' < oo p + (2 ^ rr p - 1) then p else 0

/-- Position of the symbol of aux axis `i` under `symEnc`. -/
def symPos (L p0 : ℕ) (rr oo : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < L - 1 then posK p0 i else outPos L rr oo (i - (L - 1))

/-- Letter code of the symbol of aux axis `i` under `symEnc`. -/
def symLet (L p0 : ℕ) (rr oo : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < L - 1 then 0 else i - (L - 1) - oo (symPos L p0 rr oo i) + 1

theorem symEnc_symm_inl : (Shape.symEnc (S := S)).symm (.inl ()) = ⟨S.p₀, 0⟩ := by
  rw [Equiv.symm_apply_eq]
  show Sum.inl () = Shape.symVal ⟨S.p₀, 0⟩
  simp [Shape.symVal]

theorem symEnc_symm_in (k : Fin (S.L - 1)) :
    (Shape.symEnc (S := S)).symm (.inr ⟨k, S.lt_auxDim _ k.isLt⟩) = ⟨(inEquiv S k).1, 0⟩ := by
  rw [Equiv.symm_apply_eq]
  show _ = Shape.symVal _
  unfold Shape.symVal
  rw [dif_pos rfl, dif_neg (inEquiv S k).2]
  exact congrArg Sum.inr (auxIndex_inEquiv S k).symm

theorem symEnc_symm_out (P : Fin S.L) (y : S.Letter P) (hy : y ≠ 0) :
    (Shape.symEnc (S := S)).symm (.inr (S.auxIndex (.inl ⟨P, ⟨y, hy⟩⟩))) = ⟨P, y⟩ := by
  rw [Equiv.symm_apply_eq]
  show _ = Shape.symVal _
  unfold Shape.symVal
  rw [dif_neg hy]

variable (rr oo : ℕ → ℕ) (hr : ∀ p : Fin S.L, rr p.val = S.r p)
  (ho : ∀ p : Fin S.L, oo p.val = S.outOffset p)

include hr ho in
theorem outPos_eq (P : Fin S.L) (y : S.Letter P) (hy : y ≠ 0) :
    outPos S.L rr oo (S.outOffset P + ((bits (S.r P)).loc y - 1)) = P.val := by
  have h1 := Shape.loc_pos y hy
  have h2 := Shape.loc_lt y
  unfold outPos
  rw [Finset.sum_eq_single P.val]
  · rw [if_pos ⟨by rw [ho P]; omega, by rw [ho P, hr P]; omega⟩]
  · intro p hp hne
    have hpL := Finset.mem_range.1 hp
    refine if_neg fun ⟨c1, c2⟩ => ?_
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := S.outOffset_add_le_of_lt (p := ⟨p, hpL⟩) (q := P) hlt
      rw [ho ⟨p, hpL⟩, hr ⟨p, hpL⟩] at c2
      omega
    · have := S.outOffset_add_le_of_lt (p := P) (q := ⟨p, hpL⟩) hgt
      rw [ho ⟨p, hpL⟩] at c1
      omega
  · intro h; exact absurd (Finset.mem_range.2 P.isLt) h

/-! ## Charged charts -/

/-- Bit of the frame image `frm u isDual (act j ζ)` at the symbol `(P, l)` (letter code `l`):
`b` is the query bit `ζ_j`, `z` the bits of the half `ζ` (aux axis `i` at `m + i`), `vl` the
letter codes of `u`, `rr`/`oo` the letter widths and out offsets. -/
def frmNat (m L p0 : ℕ) (isDual : Bool) (rr oo vl : ℕ → ℕ) (b : ℕ) (z : ℕ → ℕ) (P l : ℕ) : ℕ :=
  (b * (if vl P = l then 1 else 0) +
    (if l = vl P then ∑ k ∈ range (L - 1), frow p0 isDual P k * z (m + k)
     else z (m + ((L - 1) + (oo P + (xorN (rr P) l (vl P) - 1)))))) % 2

/-- Bit `c` of the half `enc j (spect j ζs) (frm u isDual (act j ζf))`. -/
def encBit (m L p0 j : ℕ) (isDual : Bool) (rr oo vl : ℕ → ℕ) (zs zf : ℕ → ℕ) (c : ℕ) : ℕ :=
  if c < m then (if c = j then frmNat m L p0 isDual rr oo vl (zf j) zf p0 0 else zs c)
  else frmNat m L p0 isDual rr oo vl (zf j) zf (symPos L p0 rr oo (c - m)) (symLet L p0 rr oo (c - m))

/-- Image address of a column word under the charged source column map. -/
def chargedSrcNat (m a L p0 j : ℕ) (rr oo vl : ℕ → ℕ) (w : ℕ) : ℕ :=
  ∑ b ∈ range (2 * (m + a)),
    (if b < m + a then encBit m L p0 j false rr oo vl (wbit w) (wbit w) b
     else encBit m L p0 j true rr oo vl (fun c => wbit w (m + a + c)) (fun c => wbit w (m + a + c))
       (b - (m + a))) * 2 ^ b

/-- Image address of a column word under the charged destination column map. -/
def chargedDstNat (m a L p0 j : ℕ) (rr oo vl : ℕ → ℕ) (w : ℕ) : ℕ :=
  ∑ b ∈ range (2 * (m + a)),
    (if b < m + a then encBit m L p0 j true rr oo vl (wbit w) (fun c => wbit w (m + a + c)) b
     else encBit m L p0 j false rr oo vl (fun c => wbit w (m + a + c)) (wbit w) (b - (m + a))) * 2 ^ b

/-- The column chirp bit. -/
def chirpNat (m a j w : ℕ) : ℕ :=
  (wbit w j * wbit w (m + a + j) + ∑ i ∈ range a, wbit w (m + i) * wbit w (m + a + (m + i))) % 2

variable (vl : ℕ → ℕ)

include hr ho in
theorem kap_val {m : ℕ} (u : S.Label) (isDual : Bool)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (u p)) (j : Fin m)
    (ζ : Half.Phys m S.auxDim) (z : ℕ → ℕ) (hz : ∀ ω, (ζ ω).val = z (pos m S.auxDim false ω).val)
    (P : Fin S.L) (l : S.Letter P) :
    (S.frm hL u isDual (Half.act j ζ) ⟨P, l⟩).val =
      frmNat m S.L S.p₀ isDual rr oo vl (z j) z P.val ((bits (S.r P)).loc l) := by
  rw [frm_act, Pi.add_apply, Pi.smul_apply, smul_eq_mul, frm_sym]
  have hzj : (ζ (.inl j)).val = z j := by rw [hz, pos_false_inl]
  have hleq : (l = u P) ↔ ((bits (S.r P)).loc l = vl P) := by
    rw [hv]; exact ⟨fun h => by rw [h], fun h => (bits _).inj h⟩
  have hind : S.ind u ⟨P, l⟩ = if u P = l then 1 else 0 := rfl
  unfold frmNat
  by_cases h : l = u P
  · rw [dif_pos h, hind, if_pos h.symm, if_pos (hleq.1 h).symm, if_pos (hleq.1 h),
      ZMod.val_add, ZMod.val_mul, val_lin, hzj, ZMod.val_one]
    have hs : ∑ k : Fin (S.L - 1), frow S.p₀ isDual P k * (ζ (.inr ⟨k, S.lt_auxDim _ k.isLt⟩)).val =
        ∑ k ∈ range (S.L - 1), frow S.p₀ isDual P k * z (m + k) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => frow S.p₀ isDual P k * z (m + k))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hz, pos_false_inr]
    rw [hs]
    generalize ∑ k ∈ range (S.L - 1), frow S.p₀ isDual P k * z (m + k) = A
    omega
  · have hne : l + u P ≠ 0 := fun e => h (S.eq_of_add_eq_zero' e)
    have heq : (S.auxIndex (.inl ⟨P, ⟨l + u P, hne⟩⟩)).val =
        (S.L - 1) + (oo P + (xorN (rr P) ((bits (S.r P)).loc l) (vl P) - 1)) := by
      rw [S.auxIndex_out, loc_add, ← hv P, ← ho P, hr P]
    have hlt : z (m + (S.auxIndex (.inl ⟨P, ⟨l + u P, hne⟩⟩)).val) < 2 := by
      rw [← pos_false_inr (m := m), ← hz]; exact ZMod.val_lt _
    rw [heq] at hlt
    rw [dif_neg h, hind, if_neg (Ne.symm h), mul_zero, zero_add,
      if_neg (fun e => h (hleq.2 e.symm)), if_neg (fun e => h (hleq.2 e)), hz,
      pos_false_inr, heq, mul_zero, zero_add, Nat.mod_eq_of_lt hlt]

/-- Bit `c` of `enc j (spect j ζs) κ`, where `zs` are the bits of `ζs` and `K P l` is the value
of `κ` at the symbol `(P, l)` (letter code `l`). -/
def encBitK (m L p0 j : ℕ) (rr oo : ℕ → ℕ) (zs : ℕ → ℕ) (K : ℕ → ℕ → ℕ) (c : ℕ) : ℕ :=
  if c < m then (if c = j then K p0 0 else zs c)
  else K (symPos L p0 rr oo (c - m)) (symLet L p0 rr oo (c - m))

include hr ho in
theorem enc_bitK {m : ℕ} (j : Fin m) (ζs : Half.Phys m S.auxDim) (zs : ℕ → ℕ) (κ : Space S.Sym)
    (K : ℕ → ℕ → ℕ) (hzs : ∀ ω, (ζs ω).val = zs (pos m S.auxDim false ω).val)
    (hK : ∀ (P : Fin S.L) (l : S.Letter P), (κ ⟨P, l⟩).val = K P.val ((bits (S.r P)).loc l))
    (ω : Fin m ⊕ Fin S.auxDim) :
    ((Shape.enc j (Half.spect j ζs) κ) ω).val =
      encBitK m S.L S.p₀ j rr oo zs K (pos m S.auxDim false ω).val := by
  rcases ω with k | i
  · rw [pos_false_inl]
    unfold encBitK
    rw [if_pos k.isLt]
    by_cases hk : k = j
    · subst hk
      rw [if_pos rfl]
      simp only [Shape.enc, dite_true]
      rw [symEnc_symm_inl, hK, loc_zero]
    · rw [if_neg (fun e => hk (Fin.ext e))]
      simp only [Shape.enc, hk, dite_false, Half.spect]
      rw [hzs, pos_false_inl]
  · rw [pos_false_inr]
    unfold encBitK
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    simp only [Shape.enc]
    by_cases hi : i.val < S.L - 1
    · have hs := symEnc_symm_in ⟨i.val, hi⟩
      rw [Fin.eta] at hs
      rw [hs, hK, loc_zero]
      simp only [symPos, symLet, if_pos hi, inEquiv_val]
    · obtain ⟨⟨P, y, hy⟩, rfl⟩ := S.axis_out i (by omega)
      rw [symEnc_symm_out, hK]
      have h1 := Shape.loc_pos y hy
      have hval := S.auxIndex_out P y hy
      have hpos : symPos S.L S.p₀ rr oo (S.auxIndex (.inl ⟨P, ⟨y, hy⟩⟩)).val = P.val := by
        unfold symPos
        rw [if_neg hi, hval, Nat.add_sub_cancel_left, outPos_eq rr oo hr ho P y hy]
      have hlet : symLet S.L S.p₀ rr oo (S.auxIndex (.inl ⟨P, ⟨y, hy⟩⟩)).val = (bits (S.r P)).loc y := by
        unfold symLet
        rw [if_neg hi, hpos, ho P, hval]
        omega
      rw [hpos, hlet]

include hr ho in
theorem enc_bit {m : ℕ} (u : S.Label) (isDual : Bool)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (u p)) (j : Fin m)
    (ζs ζf : Half.Phys m S.auxDim) (zs zf : ℕ → ℕ)
    (hzs : ∀ ω, (ζs ω).val = zs (pos m S.auxDim false ω).val)
    (hzf : ∀ ω, (ζf ω).val = zf (pos m S.auxDim false ω).val) (ω : Fin m ⊕ Fin S.auxDim) :
    ((Shape.enc j (Half.spect j ζs) (S.frm hL u isDual (Half.act j ζf))) ω).val =
      encBit m S.L S.p₀ j isDual rr oo vl zs zf (pos m S.auxDim false ω).val :=
  enc_bitK rr oo hr ho j ζs zs _ (frmNat m S.L S.p₀ isDual rr oo vl (zf j) zf) hzs
    (kap_val hL rr oo hr ho vl u isDual hv j ζf zf hzf) ω

theorem chirp_val {m : ℕ} (j : Fin m) (w : ℕ) (hw : w < 2 ^ (2 * (m + S.auxDim))) :
    ColumnChart.colSign (Shape.chirpCol (S := S) j ∘ colSplit) w = chirpNat m S.auxDim j w := by
  rw [colSign_split]
  unfold Shape.chirpCol chirpNat
  have h1 : ∀ ω, ((inP m S.auxDim w).1 ω).val = wbit w (pos m S.auxDim false ω).val :=
    fun ω => inP_val w hw false ω
  have h2 : ∀ ω, ((inP m S.auxDim w).2 ω).val = wbit w (m + S.auxDim + (pos m S.auxDim false ω).val) :=
    fun ω => by rw [← pos_true]; exact inP_val w hw true ω
  rw [ZMod.val_add, ZMod.val_mul, ColumnChart.val_sum, h1, h2, pos_false_inl]
  have hs : ∑ i : Fin S.auxDim, ((inP m S.auxDim w).1 (.inr i) * (inP m S.auxDim w).2 (.inr i)).val =
      ∑ i ∈ range S.auxDim, wbit w (m + i) * wbit w (m + S.auxDim + (m + i)) % 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => wbit w (m + i) * wbit w (m + S.auxDim + (m + i)) % 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ZMod.val_mul, h1, h2, pos_false_inr]
  rw [hs, ← Finset.sum_nat_mod]
  generalize ∑ i ∈ range S.auxDim, wbit w (m + i) * wbit w (m + S.auxDim + (m + i)) = A
  generalize wbit w j * wbit w (m + S.auxDim + j) = X
  omega

include hr ho in
theorem chargedSrc_entry {m : ℕ} (v : S.Label) (j : Fin m)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (v p)) (w : ℕ)
    (hw : w < 2 ^ (2 * (m + S.auxDim))) :
    (ColumnChart.colImage (colMap (Equiv.ofBijective _ (Shape.chargedSrcCol_bijective hL v j))) w,
      ColumnChart.colSign (Shape.chirpCol (S := S) j ∘ colSplit) w) =
      (chargedSrcNat m S.auxDim S.L S.p₀ j rr oo vl w, chirpNat m S.auxDim j w) := by
  refine Prod.ext ?_ (chirp_val j w hw)
  refine colImage_colMap _ w _ fun h ω => ?_
  cases h
  · show ((Shape.enc j (Half.spect j (inP m S.auxDim w).1)
      (S.frm hL v false (Half.act j (inP m S.auxDim w).1))) ω).val = _
    have hz : ∀ ω, ((inP m S.auxDim w).1 ω).val = wbit w (pos m S.auxDim false ω).val :=
      fun ω => inP_val w hw false ω
    rw [enc_bit hL rr oo hr ho vl v false hv j _ _ (wbit w) (wbit w) hz hz]
    rw [if_pos (pos_false_lt ω)]
  · show ((Shape.enc j (Half.spect j (inP m S.auxDim w).2)
      (S.frm hL v true (Half.act j (inP m S.auxDim w).2))) ω).val = _
    have hz : ∀ ω, ((inP m S.auxDim w).2 ω).val = wbit w (m + S.auxDim + (pos m S.auxDim false ω).val) :=
      fun ω => by rw [← pos_true]; exact inP_val w hw true ω
    rw [enc_bit hL rr oo hr ho vl v true hv j _ _ (fun c => wbit w (m + S.auxDim + c))
      (fun c => wbit w (m + S.auxDim + c)) hz hz, pos_true, if_neg (by omega),
      Nat.add_sub_cancel_left]

include hr ho in
theorem chargedDst_entry {m : ℕ} (u : S.Label) (j : Fin m)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (u p)) (w : ℕ)
    (hw : w < 2 ^ (2 * (m + S.auxDim))) :
    (ColumnChart.colImage (colMap (Equiv.ofBijective _ (Shape.chargedDstCol_bijective hL u j))) w,
      ColumnChart.colSign (Shape.chirpCol (S := S) j ∘ colSplit) w) =
      (chargedDstNat m S.auxDim S.L S.p₀ j rr oo vl w, chirpNat m S.auxDim j w) := by
  refine Prod.ext ?_ (chirp_val j w hw)
  refine colImage_colMap _ w _ fun h ω => ?_
  have hz1 : ∀ ω, ((inP m S.auxDim w).1 ω).val = wbit w (pos m S.auxDim false ω).val :=
    fun ω => inP_val w hw false ω
  have hz2 : ∀ ω, ((inP m S.auxDim w).2 ω).val = wbit w (m + S.auxDim + (pos m S.auxDim false ω).val) :=
    fun ω => by rw [← pos_true]; exact inP_val w hw true ω
  cases h
  · show ((Shape.enc j (Half.spect j (inP m S.auxDim w).1)
      (S.frm hL u true (Half.act j (inP m S.auxDim w).2))) ω).val = _
    rw [enc_bit hL rr oo hr ho vl u true hv j _ _ (wbit w) (fun c => wbit w (m + S.auxDim + c)) hz1 hz2]
    rw [if_pos (pos_false_lt ω)]
  · show ((Shape.enc j (Half.spect j (inP m S.auxDim w).2)
      (S.frm hL u false (Half.act j (inP m S.auxDim w).1))) ω).val = _
    rw [enc_bit hL rr oo hr ho vl u false hv j _ _ (fun c => wbit w (m + S.auxDim + c)) (wbit w) hz2 hz1, pos_true, if_neg (by omega),
      Nat.add_sub_cancel_left]

variable {f : ℕ}

include hr ho in
/-- The charged destination chart of `w` at query `j`; `vl p` is the letter code of `w p`. -/
theorem dstChart_tape (w : S.Label) (j : Fin m)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (w p)) :
    (Shape.dstChart (f := f) hL w j).tape = AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
      (Tape.tab (2 ^ (2 * (m + S.auxDim))) fun x =>
        (chargedDstNat m S.auxDim S.L S.p₀ j rr oo vl x, chirpNat m S.auxDim j x)) f := by
  unfold Shape.dstChart
  rw [← ColumnChart.liftColumns_digits]
  congr 1
  exact digits_eq_tab _ _ _ fun x hx => chargedDst_entry hL rr oo hr ho vl w j hv x hx

include hr ho in
/-- The inverse charged source chart of `v` at query `j`: the forward table of
`chargedSrcCol`, scattered to its image addresses. -/
theorem srcChartInv_tape (v : S.Label) (j : Fin m)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (v p)) :
    (S.srcChartInv m f hL v j).tape = AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
      (Tape.sow (2 ^ (2 * (m + S.auxDim))) (2 ^ (2 * (m + S.auxDim))) (0, 0) fun x =>
        (chargedSrcNat m S.auxDim S.L S.p₀ j rr oo vl x, (x, chirpNat m S.auxDim j x))) f := by
  unfold Shape.srcChartInv
  rw [← ColumnChart.liftColumns_digits]
  congr 1
  rw [digits_symm_sow]
  refine sow_congr _ _ _ _ _ fun x hx => ?_
  have h := chargedSrc_entry hL rr oo hr ho vl v j hv x hx
  rw [Prod.mk.injEq] at h
  rw [h.1, h.2]

/-! ## Route charts, given the numeric route data of their halves -/

/-- Numeric route vector of a half: `K z P l` is `kap E j ζ (P, l)` for a half `ζ` with bits `z`. -/
def KapNat {m : ℕ} (E : Half S.Sym S.auxDim) (j : Fin m) (K : (ℕ → ℕ) → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ζ : Half.Phys m S.auxDim) (z : ℕ → ℕ), (∀ ω, (ζ ω).val = z (pos m S.auxDim false ω).val) →
    ∀ (P : Fin S.L) (l : S.Letter P), (Shape.kap E j ζ ⟨P, l⟩).val = K z P.val ((bits (S.r P)).loc l)

/-- Numeric route sign of a half: `g z` is `E.σ j ζ` for a half `ζ` with bits `z`. -/
def SigNat {m : ℕ} (E : Half S.Sym S.auxDim) (j : Fin m) (g : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ (ζ : Half.Phys m S.auxDim) (z : ℕ → ℕ), (∀ ω, (ζ ω).val = z (pos m S.auxDim false ω).val) →
    (E.σ j ζ).val = g z

def routeSrcNat (m a L p0 j : ℕ) (rr oo : ℕ → ℕ) (KL KR : (ℕ → ℕ) → ℕ → ℕ → ℕ) (w : ℕ) : ℕ :=
  ∑ b ∈ range (2 * (m + a)),
    (if b < m + a then encBitK m L p0 j rr oo (wbit w) (KL (wbit w)) b
     else encBitK m L p0 j rr oo (fun c => wbit w (m + a + c)) (KR fun c => wbit w (m + a + c))
       (b - (m + a))) * 2 ^ b

def routeDstNat (m a L p0 j : ℕ) (rr oo : ℕ → ℕ) (KL KR : (ℕ → ℕ) → ℕ → ℕ → ℕ) (w : ℕ) : ℕ :=
  ∑ b ∈ range (2 * (m + a)),
    (if b < m + a then encBitK m L p0 j rr oo (wbit w) (KR fun c => wbit w (m + a + c)) b
     else encBitK m L p0 j rr oo (fun c => wbit w (m + a + c)) (KL (wbit w)) (b - (m + a))) * 2 ^ b

def routeSignNat (m a j : ℕ) (gL gR : (ℕ → ℕ) → ℕ) (w : ℕ) : ℕ :=
  (gL (wbit w) + gR (fun c => wbit w (m + a + c)) + wbit w j * wbit w (m + a + j)) % 2

theorem routeSign_val {m : ℕ} (EL ER : Half S.Sym S.auxDim) (j : Fin m) (gL gR : (ℕ → ℕ) → ℕ)
    (hgL : SigNat EL j gL) (hgR : SigNat ER j gR) (w : ℕ) (hw : w < 2 ^ (2 * (m + S.auxDim))) :
    ColumnChart.colSign (RectangleBits.routeSignCol EL ER j ∘ colSplit) w =
      routeSignNat m S.auxDim j gL gR w := by
  rw [colSign_split]
  have h1 : ∀ ω, ((inP m S.auxDim w).1 ω).val = wbit w (pos m S.auxDim false ω).val :=
    fun ω => inP_val w hw false ω
  have h2 : ∀ ω, ((inP m S.auxDim w).2 ω).val = wbit w (m + S.auxDim + (pos m S.auxDim false ω).val) :=
    fun ω => by rw [← pos_true]; exact inP_val w hw true ω
  unfold RectangleBits.routeSignCol routeSignNat
  rw [ZMod.val_add, ZMod.val_add, ZMod.val_mul, hgL _ _ h1, hgR _ (fun c => wbit w (m + S.auxDim + c)) h2,
    h1, h2, pos_false_inl]
  generalize gL (wbit w) = A
  generalize gR (fun c => wbit w (m + S.auxDim + c)) = B
  generalize wbit w j * wbit w (m + S.auxDim + j) = X
  omega

include hr ho in
/-- The source route chart of a pair of halves with numeric route data. -/
theorem srcRoute_tape {m f : ℕ} (EL ER : Half S.Sym S.auxDim) (j : Fin m)
    (h : Function.Bijective (RectangleBits.srcRoutePair (m := m) EL ER j))
    (KL KR : (ℕ → ℕ) → ℕ → ℕ → ℕ) (gL gR : (ℕ → ℕ) → ℕ)
    (hKL : KapNat EL j KL) (hKR : KapNat ER j KR) (hgL : SigNat EL j gL) (hgR : SigNat ER j gR) :
    (RectangleBits.srcRoute (f := f) EL ER j h).tape = AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
      (Tape.tab (2 ^ (2 * (m + S.auxDim))) fun w =>
        (routeSrcNat m S.auxDim S.L S.p₀ j rr oo KL KR w, routeSignNat m S.auxDim j gL gR w)) f := by
  unfold RectangleBits.srcRoute
  rw [← ColumnChart.liftColumns_digits]
  congr 1
  refine digits_eq_tab _ _ _ fun w hw => Prod.ext ?_ (routeSign_val EL ER j gL gR hgL hgR w hw)
  have hz1 : ∀ ω, ((inP m S.auxDim w).1 ω).val = wbit w (pos m S.auxDim false ω).val :=
    fun ω => inP_val w hw false ω
  have hz2 : ∀ ω, ((inP m S.auxDim w).2 ω).val = wbit w (m + S.auxDim + (pos m S.auxDim false ω).val) :=
    fun ω => by rw [← pos_true]; exact inP_val w hw true ω
  refine colImage_colMap _ w _ fun hb ω => ?_
  cases hb
  · show ((Shape.enc j (Half.spect j (inP m S.auxDim w).1) (Shape.kap EL j (inP m S.auxDim w).1)) ω).val = _
    rw [enc_bitK rr oo hr ho j _ (wbit w) _ (KL (wbit w)) hz1 (hKL _ _ hz1)]
    rw [if_pos (pos_false_lt ω)]
  · show ((Shape.enc j (Half.spect j (inP m S.auxDim w).2) (Shape.kap ER j (inP m S.auxDim w).2)) ω).val = _
    rw [enc_bitK rr oo hr ho j _ (fun c => wbit w (m + S.auxDim + c)) _
      (KR fun c => wbit w (m + S.auxDim + c)) hz2 (hKR _ _ hz2), pos_true, if_neg (by omega),
      Nat.add_sub_cancel_left]

include hr ho in
/-- The destination route chart: ambient vectors swap halves, spectators stay. -/
theorem dstRoute_tape {m f : ℕ} (EL ER : Half S.Sym S.auxDim) (j : Fin m)
    (h : Function.Bijective (RectangleBits.dstRoutePair (m := m) EL ER j))
    (KL KR : (ℕ → ℕ) → ℕ → ℕ → ℕ) (gL gR : (ℕ → ℕ) → ℕ)
    (hKL : KapNat EL j KL) (hKR : KapNat ER j KR) (hgL : SigNat EL j gL) (hgR : SigNat ER j gR) :
    (RectangleBits.dstRoute (f := f) EL ER j h).tape = AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
      (Tape.tab (2 ^ (2 * (m + S.auxDim))) fun w =>
        (routeDstNat m S.auxDim S.L S.p₀ j rr oo KL KR w, routeSignNat m S.auxDim j gL gR w)) f := by
  unfold RectangleBits.dstRoute
  rw [← ColumnChart.liftColumns_digits]
  congr 1
  refine digits_eq_tab _ _ _ fun w hw => Prod.ext ?_ (routeSign_val EL ER j gL gR hgL hgR w hw)
  have hz1 : ∀ ω, ((inP m S.auxDim w).1 ω).val = wbit w (pos m S.auxDim false ω).val :=
    fun ω => inP_val w hw false ω
  have hz2 : ∀ ω, ((inP m S.auxDim w).2 ω).val = wbit w (m + S.auxDim + (pos m S.auxDim false ω).val) :=
    fun ω => by rw [← pos_true]; exact inP_val w hw true ω
  refine colImage_colMap _ w _ fun hb ω => ?_
  cases hb
  · show ((Shape.enc j (Half.spect j (inP m S.auxDim w).1) (Shape.kap ER j (inP m S.auxDim w).2)) ω).val = _
    rw [enc_bitK rr oo hr ho j _ (wbit w) _ (KR fun c => wbit w (m + S.auxDim + c)) hz1 (hKR _ _ hz2)]
    rw [if_pos (pos_false_lt ω)]
  · show ((Shape.enc j (Half.spect j (inP m S.auxDim w).2) (Shape.kap EL j (inP m S.auxDim w).1)) ω).val = _
    rw [enc_bitK rr oo hr ho j _ (fun c => wbit w (m + S.auxDim + c)) _ (KL (wbit w)) hz2 (hKL _ _ hz1),
      pos_true, if_neg (by omega), Nat.add_sub_cancel_left]

/-! ## The chirp chart -/

/-- The aux chirp bit of a column word. -/
def auxChirpNat (m a w : ℕ) : ℕ := (∑ i ∈ range a, wbit w (m + i) * wbit w (m + a + (m + i))) % 2

theorem chirpChart_tape {m f : ℕ} : (S.chirpChart m f).tape =
    AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
      (Tape.tab (2 ^ (2 * (m + S.auxDim))) fun w => (w, auxChirpNat m S.auxDim w)) f := by
  unfold Shape.chirpChart
  rw [← ColumnChart.liftColumns_digits]
  congr 1
  refine digits_eq_tab _ _ _ fun w hw => Prod.ext ?_ ?_
  · show (bits _).loc (wordOf _ w) = w
    rw [Layout.loc_atFin]; exact Nat.mod_eq_of_lt hw
  · rw [colSign_split]
    unfold Shape.auxChirpCol auxChirpNat
    have h1 : ∀ ω, ((inP m S.auxDim w).1 ω).val = wbit w (pos m S.auxDim false ω).val :=
      fun ω => inP_val w hw false ω
    have h2 : ∀ ω, ((inP m S.auxDim w).2 ω).val = wbit w (m + S.auxDim + (pos m S.auxDim false ω).val) :=
      fun ω => by rw [← pos_true]; exact inP_val w hw true ω
    have hs : ∑ i : Fin S.auxDim, ((inP m S.auxDim w).1 (.inr i) * (inP m S.auxDim w).2 (.inr i)).val =
        ∑ i ∈ range S.auxDim, wbit w (m + i) * wbit w (m + S.auxDim + (m + i)) % 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => wbit w (m + i) * wbit w (m + S.auxDim + (m + i)) % 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ZMod.val_mul, h1, h2, pos_false_inr]
    rw [ColumnChart.val_sum, hs, ← Finset.sum_nat_mod]

/-! ## Route data of a half from per-axis tables

Every route datum of a half is fixed by five small tables: the picks `pk`, the bits
`g k = Θ(1,0)(τ k)` and `gs = Θ(1,0)(star)` of the anchor image, the bits `h k = ψ(e_{τ k})`,
and the inverse `tinv` of `τ` (with `isStar` marking the star symbol). -/

/-- `kap E j ζ (P, l)` from the tables. -/
def kapK (m a j : ℕ) (pk g h : ℕ → ℕ) (gs : ℕ) (isStar tinv : ℕ → ℕ → ℕ) (z : ℕ → ℕ) (P l : ℕ) : ℕ :=
  if isStar P l = 1 then (z j * gs + ∑ k ∈ range a, (1 - pk k) * z (m + k) * h k) % 2
  else (z (m + tinv P l) + (1 - pk (tinv P l)) * z j * g (tinv P l)) % 2

/-- `E.σ j ζ` from the tables. -/
def sigK (m a j : ℕ) (pk g : ℕ → ℕ) (z : ℕ → ℕ) : ℕ :=
  (∑ k ∈ range a, pk k * z (m + k) * z j * g k) % 2

theorem theta_query (E : Half S.Sym S.auxDim) (b : F) :
    E.Θ (Sum.elim (fun _ => b) 0) = b • E.Θ (Sum.elim (fun _ => 1) 0) := by
  rw [← map_smul]; congr 1; funext c; rcases c with _ | i <;> simp

theorem rep_at {m : ℕ} (E : Half S.Sym S.auxDim) (j : Fin m) (ζ : Half.Phys m S.auxDim) (s : S.Sym) :
    E.rep j ζ s = ζ (.inl j) * E.Θ (Sum.elim (fun _ => 1) 0) s +
      (∑ i, E.zero ζ i * eu (E.τ i) s) +
      (∑ i, E.zero ζ i * E.ψ (eu (E.τ i))) * eu E.star s := by
  unfold Half.rep
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, map_sum, map_smul]
  rw [theta_query E, Pi.smul_apply, smul_eq_mul]

theorem eu_tau (E : Half S.Sym S.auxDim) (i k : Fin S.auxDim) :
    eu (E.τ i) (E.τ k) = if i = k then 1 else 0 := by
  simp only [eu, E.τinj.eq_iff]

theorem eu_tau_star (E : Half S.Sym S.auxDim) (i : Fin S.auxDim) : eu (E.τ i) E.star = 0 := by
  simp only [eu, E.τne i, ↓reduceIte]

theorem zero_val {m : ℕ} (E : Half S.Sym S.auxDim) (ζ : Half.Phys m S.auxDim) (pk : ℕ → ℕ) (z : ℕ → ℕ)
    (hpk : ∀ k : Fin S.auxDim, pk k = if E.pick k then 1 else 0)
    (hz : ∀ ω, (ζ ω).val = z (pos m S.auxDim false ω).val) (k : Fin S.auxDim) :
    (E.zero ζ k).val = (1 - pk k) * z (m + k) := by
  unfold Half.zero
  rw [hpk k]
  by_cases hp : E.pick k
  · rw [if_pos hp, if_pos hp]; simp
  · rw [if_neg hp, if_neg hp, hz, pos_false_inr]; ring

theorem kapNat_of {m : ℕ} (E : Half S.Sym S.auxDim) (j : Fin m) (pk g h : ℕ → ℕ) (gs : ℕ)
    (isStar tinv : ℕ → ℕ → ℕ)
    (hpk : ∀ k : Fin S.auxDim, pk k = if E.pick k then 1 else 0)
    (hg : ∀ k : Fin S.auxDim, (E.Θ (Sum.elim (fun _ => 1) 0) (E.τ k)).val = g k)
    (hh : ∀ k : Fin S.auxDim, (E.ψ (eu (E.τ k))).val = h k)
    (hgs : (E.Θ (Sum.elim (fun _ => 1) 0) E.star).val = gs)
    (hst : ∀ (P : Fin S.L) (l : S.Letter P), (⟨P, l⟩ : S.Sym) = E.star ↔ isStar P.val ((bits (S.r P)).loc l) = 1)
    (hti : ∀ (k : Fin S.auxDim) (P : Fin S.L) (l : S.Letter P), E.τ k = ⟨P, l⟩ →
      tinv P.val ((bits (S.r P)).loc l) = k.val) :
    KapNat E j (kapK m S.auxDim j pk g h gs isStar tinv) := by
  intro ζ z hz P l
  have hzj : (ζ (.inl j)).val = z j := by rw [hz, pos_false_inl]
  unfold kapK
  by_cases hs : (⟨P, l⟩ : S.Sym) = E.star
  · rw [if_pos ((hst P l).1 hs), hs]
    have hnT : ¬ E.inT E.star := fun ⟨i, _, he⟩ => E.τne i he
    unfold Shape.kap
    rw [if_neg hnT, rep_at]
    simp only [eu_tau_star, mul_zero, Finset.sum_const_zero, add_zero]
    rw [show eu E.star E.star = (1 : F) by simp [eu], mul_one, ZMod.val_add, ZMod.val_mul, hzj, hgs,
      ColumnChart.val_sum]
    have hs2 : ∑ i : Fin S.auxDim, (E.zero ζ i * E.ψ (eu (E.τ i))).val =
        ∑ k ∈ range S.auxDim, (1 - pk k) * z (m + k) * h k % 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => (1 - pk k) * z (m + k) * h k % 2)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ZMod.val_mul, zero_val E ζ pk z hpk hz, hh]
    rw [hs2, ← Finset.sum_nat_mod]
    generalize ∑ k ∈ range S.auxDim, (1 - pk k) * z (m + k) * h k = A
    generalize z j * gs = X
    omega
  · rw [if_neg (fun e => hs ((hst P l).2 e))]
    obtain ⟨k, hk⟩ := E.τsurj ⟨P, l⟩ hs
    rw [hti k P l hk, ← hk]
    have hzk : (ζ (.inr k)).val = z (m + k) := by rw [hz, pos_false_inr]
    have hzlt : z (m + k) < 2 := by rw [← hzk]; exact ZMod.val_lt _
    unfold Shape.kap
    by_cases hp : E.pick k
    · rw [if_pos ((E.inT_tau_iff k).2 hp), E.freq_tau, if_pos hp, hzk, hpk k, if_pos hp]
      omega
    · rw [if_neg (fun e => hp ((E.inT_tau_iff k).1 e)), rep_at]
      simp only [eu_tau, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [show eu E.star (E.τ k) = (0 : F) by simp [eu, (E.τne k).symm], mul_zero, add_zero,
        ZMod.val_add, ZMod.val_mul, hzj, hg, zero_val E ζ pk z hpk hz, hpk k, if_neg hp]
      simp only [Nat.sub_zero, one_mul]
      generalize z j * g k = X
      omega

theorem sigNat_of {m : ℕ} (E : Half S.Sym S.auxDim) (j : Fin m) (pk g : ℕ → ℕ)
    (hpk : ∀ k : Fin S.auxDim, pk k = if E.pick k then 1 else 0)
    (hg : ∀ k : Fin S.auxDim, (E.Θ (Sum.elim (fun _ => 1) 0) (E.τ k)).val = g k) :
    SigNat E j (sigK m S.auxDim j pk g) := by
  intro ζ z hz
  have hzj : (ζ (.inl j)).val = z j := by rw [hz, pos_false_inl]
  unfold Half.σ sigK
  rw [ColumnChart.val_sum, ← Fin.sum_univ_eq_sum_range (fun k => pk k * z (m + k) * z j * g k),
    Finset.sum_nat_mod]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hp : E.pick k
  · rw [if_pos hp, rep_at]
    have hz0 : E.zero ζ k = 0 := by unfold Half.zero; rw [if_pos hp]
    simp only [eu_tau, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [show eu E.star (E.τ k) = (0 : F) by simp [eu, (E.τne k).symm], mul_zero, add_zero, hz0,
      add_zero, ZMod.val_mul, ZMod.val_mul, hz, pos_false_inr, hzj, hg, hpk k, if_pos hp,
      Nat.mod_mod]
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    ring_nf
  · rw [if_neg hp, hpk k, if_neg hp]
    simp

/-! ## Tables common to all plan halves (`mkHalf`) -/

/-- Inverse of an order of the inside positions. -/
def posInv (L : ℕ) (pos : ℕ → ℕ) (P : ℕ) : ℕ := ∑ k ∈ range (L - 1), if pos k = P then k else 0

/-- Star marker: the star is `(ps, u_ps)`. -/
def isStarN (ps : ℕ) (vl : ℕ → ℕ) (P l : ℕ) : ℕ := if P = ps ∧ l = vl P then 1 else 0

/-- The axis carrying the symbol `(P, l)`. -/
def tinvN (L : ℕ) (rr oo vl pos : ℕ → ℕ) (P l : ℕ) : ℕ :=
  if l = vl P then posInv L pos P else (L - 1) + (oo P + (xorN (rr P) l (vl P) - 1))

include hr ho in
theorem out_axis_num (k : Fin S.auxDim) (hk : S.L - 1 ≤ k.val) :
    ∃ (P : Fin S.L) (y : S.Letter P) (hy : y ≠ 0), S.auxIndex (.inl ⟨P, ⟨y, hy⟩⟩) = k ∧
      symPos S.L S.p₀ rr oo k = P.val ∧ symLet S.L S.p₀ rr oo k = (bits (S.r P)).loc y := by
  obtain ⟨⟨P, y, hy⟩, rfl⟩ := S.axis_out k hk
  have hi : ¬ (S.auxIndex (.inl ⟨P, ⟨y, hy⟩⟩)).val < S.L - 1 := by omega
  have h1 := Shape.loc_pos y hy
  have hval := S.auxIndex_out P y hy
  have hpos : symPos S.L S.p₀ rr oo (S.auxIndex (.inl ⟨P, ⟨y, hy⟩⟩)).val = P.val := by
    unfold symPos
    rw [if_neg hi, hval, Nat.add_sub_cancel_left, outPos_eq rr oo hr ho P y hy]
  refine ⟨P, y, hy, rfl, hpos, ?_⟩
  unfold symLet
  rw [if_neg hi, hpos, ho P, hval]
  omega

theorem mkHalf_theta1 (u : S.Label) (isDual : Bool) (A : Space S.Sym →ₗ[F] Space S.Sym)
    (hA : Function.Injective A) (ψ : Space S.Sym →ₗ[F] F)
    (hψ : ∀ y : Space S.Sym, (∑ p : Fin S.L, y ⟨p, u p⟩) = 0 → ψ (A y) = 0)
    (ps : Fin S.L) (O : S.Order ps) (hψs : ψ (eu ⟨ps, u ps⟩) = 1)
    (pick : Fin S.auxDim → Prop) [DecidablePred pick]
    (hpick : ∀ i, pick i → ψ (eu (S.tauOf u O.pos i)) = 0) :
    (S.mkHalf hL u isDual A hA ψ hψ ps O hψs pick hpick).Θ (Sum.elim (fun _ => 1) 0) = A (S.ind u) := by
  have h : (Sum.elim (fun _ => (1 : F)) 0 : Space (Unit ⊕ Fin S.auxDim)) = eu (.inl ()) := by
    funext c; rcases c with _ | i <;> simp [eu]
  show A (S.frm hL u isDual (Sum.elim (fun _ => 1) 0)) = _
  rw [h, frm_eu]

variable (vl : ℕ → ℕ)

theorem star_iff (u : S.Label) (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (u p))
    (ps : Fin S.L) (P : Fin S.L) (l : S.Letter P) :
    (⟨P, l⟩ : S.Sym) = ⟨ps, u ps⟩ ↔ isStarN ps.val vl P.val ((bits (S.r P)).loc l) = 1 := by
  unfold isStarN
  by_cases hP : P = ps
  · subst hP
    rw [S.sym_eq_iff, hv]
    constructor
    · intro h; rw [h, if_pos ⟨rfl, rfl⟩]
    · intro h
      by_cases h' : (bits (S.r P)).loc l = (bits (S.r P)).loc (u P)
      · exact (bits _).inj h'
      · rw [if_neg (fun e => h' e.2)] at h; exact absurd h (by norm_num)
  · have hne : (⟨P, l⟩ : S.Sym) ≠ ⟨ps, u ps⟩ := S.sym_ne_of_fst hP
    rw [if_neg (fun e => hP (Fin.ext e.1))]
    simp [hne]

include hr ho in
theorem tinv_eq (u : S.Label) (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (u p))
    {ps : Fin S.L} (O : S.Order ps) (pos : ℕ → ℕ) (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val)
    (k : Fin S.auxDim) (P : Fin S.L) (l : S.Letter P) (hk : S.tauOf u O.pos k = ⟨P, l⟩) :
    tinvN S.L rr oo vl pos P.val ((bits (S.r P)).loc l) = k.val := by
  unfold tinvN
  by_cases hi : k.val < S.L - 1
  · rw [S.tauOf_lt u O.pos k hi] at hk
    have hP : O.pos ⟨k.val, hi⟩ = P := congrArg Sigma.fst hk
    subst hP
    rw [← (S.sym_eq_iff _ _).1 hk, ← hv, if_pos rfl]
    unfold posInv
    rw [Finset.sum_eq_single k.val]
    · rw [if_pos (hpos ⟨k.val, hi⟩).symm]
    · intro k' hk' hne
      refine if_neg fun e => hne ?_
      have := O.inj (Fin.ext ((hpos ⟨k', Finset.mem_range.1 hk'⟩).trans e))
      exact congrArg Fin.val this
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  · obtain ⟨⟨p, y, hy⟩, rfl⟩ := S.axis_out k (by omega)
    rw [S.tauOf_out] at hk
    have hP : p = P := congrArg Sigma.fst hk
    subst hP
    have hl : u p + y = l := (S.sym_eq_iff _ _).1 hk
    subst hl
    have hne : (bits (S.r p)).loc (u p + y) ≠ vl p := by
      rw [hv]; intro e
      have := (bits _).inj e
      exact Shape.add_ne_self (u p) y hy this
    have h2 : u p + y + u p = y := by
      funext i; simp only [Pi.add_apply]
      generalize u p i = a; generalize y i = b
      revert a b; decide
    rw [if_neg hne, S.auxIndex_out, hr p, hv p, ← loc_add, h2, ho p]

/-! ## Per-kind route tables -/

/-- Anchor bit at an inside symbol, source rectangles. -/
def gSrc (dm pt P : ℕ) : ℕ := if wbit dm P = 0 ∧ P ≠ pt then 0 else 1
/-- `|I| = #{q ∉ D}`. -/
def cardIN (L dm : ℕ) : ℕ := ∑ q ∈ range L, if wbit dm q = 0 then 1 else 0
/-- Anchor bit at an inside symbol, destination rectangles. -/
def gDst (L dm pt P : ℕ) : ℕ := if P = pt then cardIN L dm % 2 else 1
/-- Functional bit at an inside symbol, source rectangles. -/
def hSrc (pt P : ℕ) : ℕ := if P = pt then 0 else 1
/-- Functional bit at an inside symbol, destination rectangles. -/
def hDst (dm pt P : ℕ) : ℕ := ((if P = pt then 1 else 0) + wbit dm P) % 2
/-- A per-axis table from its inside values (out axes give `0`). -/
def inTab (L : ℕ) (fin pos : ℕ → ℕ) (k : ℕ) : ℕ := if k < L - 1 then fin (pos k) else 0
/-- Blue bit of the out symbol of axis `k` for the label with letter codes `vl`. -/
def outBlue (L p0 : ℕ) (rr oo vl : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  bl (symPos L p0 rr oo k) (xorN (rr (symPos L p0 rr oo k)) (vl (symPos L p0 rr oo k)) (symLet L p0 rr oo k))
def pkSrc (L p0 : ℕ) (rr oo vl : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 1 else if L - 1 ≤ k ∧ outBlue L p0 rr oo vl bl k = 1 then 1 else 0
def pkDst (L p0 dm : ℕ) (rr oo vl : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  if k < cardIN L dm - 1 then 1 else if L - 1 ≤ k ∧ outBlue L p0 rr oo vl bl k ≠ 1 then 1 else 0
def pkPlainSrc (L p0 : ℕ) (rr oo vl : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  if L - 1 ≤ k ∧ outBlue L p0 rr oo vl bl k = 1 then 1 else 0
def pkPlainDst (L p0 : ℕ) (rr oo vl : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  if L - 1 ≤ k ∧ outBlue L p0 rr oo vl bl k ≠ 1 then 1 else 0

theorem tab_of (u : S.Label) {ps : Fin S.L} (O : S.Order ps) (pos : ℕ → ℕ)
    (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val) (Fn : S.Sym → F) (fin : ℕ → ℕ)
    (hin : ∀ P : Fin S.L, (Fn ⟨P, u P⟩).val = fin P.val)
    (hout : ∀ (P : Fin S.L) (y : S.Letter P), y ≠ 0 → Fn ⟨P, u P + y⟩ = 0) (k : Fin S.auxDim) :
    (Fn (S.tauOf u O.pos k)).val = inTab S.L fin pos k := by
  unfold inTab
  by_cases hi : k.val < S.L - 1
  · rw [if_pos hi, S.tauOf_lt u O.pos k hi, hin, hpos]
  · rw [if_neg hi]
    obtain ⟨⟨P, y, hy⟩, rfl⟩ := S.axis_out k (by omega)
    rw [S.tauOf_out, hout P y hy]; rfl

include hr ho in
theorem outBlue_iff (u : S.Label) (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (u p))
    (blue : S.Sym → Prop) (bl : ℕ → ℕ → ℕ)
    (hbl : ∀ (P : Fin S.L) (l : S.Letter P), blue ⟨P, l⟩ ↔ bl P.val ((bits (S.r P)).loc l) = 1)
    (o : Fin (S.L - 1) → Fin S.L) (k : Fin S.auxDim) (hk : S.L - 1 ≤ k.val) :
    blue (S.tauOf u o k) ↔ outBlue S.L S.p₀ rr oo vl bl k = 1 := by
  obtain ⟨P, y, hy, rfl, hsp, hsl⟩ := out_axis_num rr oo hr ho k hk
  rw [S.tauOf_out, hbl, loc_add]
  unfold outBlue
  rw [hsp, hsl, hr P, hv P]

theorem cast_card_val (n : ℕ) : ((n : F)).val = n % 2 := val_natCast2 n

theorem card_I_eq (R : S.Rect) (dm : ℕ) (hD : ∀ q : Fin S.L, q ∈ R.D ↔ wbit dm q.val = 1) :
    R.I.card = cardIN S.L dm := by
  have hIeq : R.I = (univ.filter (fun q => q ∉ R.D)).image (fun q => (⟨q, R.v q⟩ : S.Sym)) := by
    ext ⟨q, l⟩
    simp only [Shape.Rect.I, mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hq, hl⟩; exact ⟨q, hq, by rw [hl]⟩
    · rintro ⟨q', hq', he⟩
      cases he
      exact ⟨hq', rfl⟩
  rw [hIeq, card_image_of_injective _ (fun a b h => (S.mk_eq_iff R.v).1 h), card_filter]
  unfold cardIN
  rw [← Fin.sum_univ_eq_sum_range (fun q => if wbit dm q = 0 then 1 else 0)]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q ∈ R.D
  · have : wbit dm q.val ≠ 0 := fun e => (notMem_iff S R.D dm hD q).2 e hq
    simp [hq, this]
  · have : wbit dm q.val = 0 := (notMem_iff S R.D dm hD q).1 hq
    simp [hq, this]

section RectEval
variable (R : S.Rect) (dm pt : ℕ) (hD : ∀ q : Fin S.L, q ∈ R.D ↔ wbit dm q.val = 1) (hpt : R.pt.val = pt)

include hD hpt in
theorem srcA_in (P : Fin S.L) :
    (Chart.src R.I R.t (S.ind R.v) ⟨P, R.v P⟩).val = gSrc dm pt P.val := by
  have hI : (⟨P, R.v P⟩ : S.Sym) ∈ R.I ↔ P ∉ R.D := by simp [Shape.Rect.I]
  have ht : (⟨P, R.v P⟩ : S.Sym) = R.t ↔ P = R.pt := S.mk_eq_iff R.v
  have hc : (wbit dm P.val = 0 ∧ P.val ≠ pt) ↔ (P ∉ R.D ∧ P ≠ R.pt) := by
    simp only [notMem_iff S R.D dm hD P, Ne, Fin.ext_iff, hpt]
  unfold Chart.src gSrc
  by_cases h : P ∉ R.D ∧ P ≠ R.pt
  · rw [if_pos ⟨hI.2 h.1, fun e => h.2 (ht.1 e)⟩, if_pos (hc.2 h)]
    simp [Shape.ind, Shape.Rect.t]
  · rw [if_neg (fun h' => h ⟨hI.1 h'.1, fun e => h'.2 (ht.2 e)⟩), if_neg (fun h' => h (hc.1 h'))]
    simp [Shape.ind]; rfl

theorem srcA_out (P : Fin S.L) (y : S.Letter P) (hy : y ≠ 0) :
    Chart.src R.I R.t (S.ind R.v) ⟨P, R.v P + y⟩ = 0 := by
  have hI : (⟨P, R.v P + y⟩ : S.Sym) ∉ R.I := by
    simp only [Shape.Rect.I, mem_filter, mem_univ, true_and, not_and]
    intro _ h; exact Shape.add_ne_self (R.v P) y hy h.symm
  rw [Chart.src_out _ _ _ hI]
  simp only [Shape.ind, ite_eq_right_iff]
  intro h; exact absurd h.symm (Shape.add_ne_self (R.v P) y hy)

theorem srcψ_in (P : Fin S.L) : (R.ψsrc (eu ⟨P, R.v P⟩)).val = hSrc R.pt.val P.val := by
  show (∑ p ∈ univ.erase R.pt, eu (⟨P, R.v P⟩ : S.Sym) ⟨p, R.v p⟩).val = _
  simp only [eu, S.mk_eq_iff R.v]
  rw [Finset.sum_ite_eq]
  unfold hSrc
  by_cases h : P = R.pt
  · subst h; simp
  · rw [if_neg (fun e => h (Fin.ext e))]; simp [h]; rfl

theorem srcψ_out (P : Fin S.L) (y : S.Letter P) (hy : y ≠ 0) : R.ψsrc (eu ⟨P, R.v P + y⟩) = 0 := by
  show ∑ p ∈ univ.erase R.pt, eu (⟨P, R.v P + y⟩ : S.Sym) ⟨p, R.v p⟩ = 0
  exact Finset.sum_eq_zero fun q _ => by simp [eu, S.out_ne R.v y hy]

theorem t_w : R.t = ⟨R.pt, R.w R.pt⟩ := by unfold Shape.Rect.t; rw [R.agree R.pt R.hpt]

theorem t_memI : R.t ∈ R.I := by simp [Shape.Rect.I, Shape.Rect.t, R.hpt]

include hD hpt in
theorem dstA_in (P : Fin S.L) :
    (Chart.dst R.I R.t (S.ind R.w) ⟨P, R.w P⟩).val = gDst S.L dm pt P.val := by
  have ht : (⟨P, R.w P⟩ : S.Sym) = R.t ↔ P = R.pt := by rw [t_w]; exact S.mk_eq_iff R.w
  unfold Chart.dst gDst
  by_cases h : P = R.pt
  · rw [if_pos (ht.2 h), if_pos (by rw [h, hpt])]
    have hs : ∑ z ∈ R.I, S.ind R.w z = ∑ _z ∈ R.I, (1 : F) := by
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [Shape.Rect.I, mem_filter, mem_univ, true_and] at hz
      simp [Shape.ind, R.agree _ hz.1, hz.2]
    rw [hs, Finset.sum_const, nsmul_eq_mul, mul_one, cast_card_val, card_I_eq R dm hD]
  · rw [if_neg (fun e => h (ht.1 e)), if_neg (fun e => h (Fin.ext (e.trans hpt.symm)))]
    simp [Shape.ind]; rfl

theorem dstA_out (P : Fin S.L) (y : S.Letter P) (hy : y ≠ 0) :
    Chart.dst R.I R.t (S.ind R.w) ⟨P, R.w P + y⟩ = 0 := by
  have hI : (⟨P, R.w P + y⟩ : S.Sym) ∉ R.I := by
    simp only [Shape.Rect.I, mem_filter, mem_univ, true_and, not_and]
    intro hP h
    rw [← R.agree P hP] at h
    exact Shape.add_ne_self (R.w P) y hy h.symm
  rw [Chart.dst_out _ _ (t_memI R) _ hI]
  simp only [Shape.ind, ite_eq_right_iff]
  intro h; exact absurd h.symm (Shape.add_ne_self (R.w P) y hy)

include hD hpt in
theorem dstψ_in (P : Fin S.L) : (R.ψdst (eu ⟨P, R.w P⟩)).val = hDst dm pt P.val := by
  show (eu (⟨P, R.w P⟩ : S.Sym) R.t + ∑ p ∈ R.D, eu (⟨P, R.w P⟩ : S.Sym) ⟨p, R.w p⟩).val = _
  rw [t_w]
  simp only [eu, S.mk_eq_iff R.w]
  rw [Finset.sum_ite_eq, ZMod.val_add]
  unfold hDst
  have hb : wbit dm P.val = if P ∈ R.D then 1 else 0 := by
    by_cases hP : P ∈ R.D
    · rw [if_pos hP]; exact (hD P).1 hP
    · rw [if_neg hP]; exact (notMem_iff S R.D dm hD P).1 hP
  rw [hb]
  have hp : (P = R.pt) ↔ (P.val = pt) := by rw [Fin.ext_iff, hpt]
  have e1 : (if P = R.pt then (1 : F) else 0).val = if P.val = pt then 1 else 0 := by
    by_cases h1 : P = R.pt
    · rw [if_pos h1, if_pos (hp.1 h1)]; rfl
    · rw [if_neg h1, if_neg (fun e => h1 (hp.2 e))]; rfl
  have e2 : (if P ∈ R.D then (1 : F) else 0).val = if P ∈ R.D then 1 else 0 := by
    by_cases h2 : P ∈ R.D
    · rw [if_pos h2, if_pos h2]; rfl
    · rw [if_neg h2, if_neg h2]; rfl
  rw [e1, e2]

theorem dstψ_out (P : Fin S.L) (y : S.Letter P) (hy : y ≠ 0) : R.ψdst (eu ⟨P, R.w P + y⟩) = 0 := by
  show eu (⟨P, R.w P + y⟩ : S.Sym) R.t + ∑ p ∈ R.D, eu (⟨P, R.w P + y⟩ : S.Sym) ⟨p, R.w p⟩ = 0
  rw [t_w]
  simp only [eu, S.out_ne R.w y hy, ↓reduceIte, Finset.sum_const_zero, add_zero]

end RectEval

theorem ind_in (u : S.Label) (P : Fin S.L) : (S.ind u ⟨P, u P⟩).val = 1 := by simp [Shape.ind]; rfl

theorem ind_out (u : S.Label) (P : Fin S.L) (y : S.Letter P) (hy : y ≠ 0) : S.ind u ⟨P, u P + y⟩ = 0 := by
  simp only [Shape.ind, ite_eq_right_iff]
  intro h; exact absurd h.symm (Shape.add_ne_self (u P) y hy)

theorem ψOf_in (u : S.Label) (P : Fin S.L) : (Shape.PlainRect.ψOf u (eu ⟨P, u P⟩)).val = 1 := by
  show (∑ p, eu (⟨P, u P⟩ : S.Sym) ⟨p, u p⟩).val = 1
  simp only [eu, S.mk_eq_iff u]
  rw [Finset.sum_ite_eq]; simp; rfl

theorem ψOf_out (u : S.Label) (P : Fin S.L) (y : S.Letter P) (hy : y ≠ 0) :
    Shape.PlainRect.ψOf u (eu ⟨P, u P + y⟩) = 0 := by
  show ∑ p, eu (⟨P, u P + y⟩ : S.Sym) ⟨p, u p⟩ = 0
  exact Finset.sum_eq_zero fun q _ => by simp [eu, S.out_ne u y hy]

/-! ## Route data of the four kinds of halves -/

/-- Route vector of a source-rectangle half. -/
def srcKap (m a L p0 j : ℕ) (rr oo vl pos : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (dm pt ps : ℕ) :
    (ℕ → ℕ) → ℕ → ℕ → ℕ :=
  kapK m a j (pkSrc L p0 rr oo vl bl) (inTab L (gSrc dm pt) pos) (inTab L (hSrc pt) pos)
    (gSrc dm pt ps) (isStarN ps vl) (tinvN L rr oo vl pos)
def srcSig (m a L p0 j : ℕ) (rr oo vl pos : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (dm pt : ℕ) : (ℕ → ℕ) → ℕ :=
  sigK m a j (pkSrc L p0 rr oo vl bl) (inTab L (gSrc dm pt) pos)
/-- Route vector of a destination-rectangle half (star = pivot). -/
def dstKap (m a L p0 j : ℕ) (rr oo vl pos : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (dm pt : ℕ) :
    (ℕ → ℕ) → ℕ → ℕ → ℕ :=
  kapK m a j (pkDst L p0 dm rr oo vl bl) (inTab L (gDst L dm pt) pos) (inTab L (hDst dm pt) pos)
    (gDst L dm pt pt) (isStarN pt vl) (tinvN L rr oo vl pos)
def dstSig (m a L p0 j : ℕ) (rr oo vl pos : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (dm pt : ℕ) : (ℕ → ℕ) → ℕ :=
  sigK m a j (pkDst L p0 dm rr oo vl bl) (inTab L (gDst L dm pt) pos)
/-- Route vector of a plain half (`isSrc` picks the blue out symbols, else the red ones). -/
def plainKap (m a L p0 j : ℕ) (rr oo vl pos : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (isSrc : Bool) (ps : ℕ) :
    (ℕ → ℕ) → ℕ → ℕ → ℕ :=
  kapK m a j (if isSrc then pkPlainSrc L p0 rr oo vl bl else pkPlainDst L p0 rr oo vl bl)
    (inTab L (fun _ => 1) pos) (inTab L (fun _ => 1) pos) 1 (isStarN ps vl) (tinvN L rr oo vl pos)
def plainSig (m a L p0 j : ℕ) (rr oo vl pos : ℕ → ℕ) (bl : ℕ → ℕ → ℕ) (isSrc : Bool) : (ℕ → ℕ) → ℕ :=
  sigK m a j (if isSrc then pkPlainSrc L p0 rr oo vl bl else pkPlainDst L p0 rr oo vl bl)
    (inTab L (fun _ => 1) pos)

section Kinds
variable (bl : ℕ → ℕ → ℕ) (pos : ℕ → ℕ) {m : ℕ} (j : Fin m)

theorem ite2 {P c1 c2 : Prop} [Decidable P] [Decidable c1] [Decidable c2] (h : P ↔ c1 ∨ c2) :
    (if c1 then 1 else if c2 then 1 else 0 : ℕ) = if P then 1 else 0 := by
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem ite1 {P c : Prop} [Decidable P] [Decidable c] (h : P ↔ c) :
    (if c then 1 else 0 : ℕ) = if P then 1 else 0 := by
  split_ifs <;> first | rfl | (exfalso; tauto)

include hr ho in
/-- Route data of any `mkHalf` from the inside/out values of `A (ind u)` and `ψ`. -/
theorem mkHalf_route (u : S.Label) (isDual : Bool) (A : Space S.Sym →ₗ[F] Space S.Sym)
    (hA : Function.Injective A) (ψ : Space S.Sym →ₗ[F] F)
    (hψ : ∀ y : Space S.Sym, (∑ p : Fin S.L, y ⟨p, u p⟩) = 0 → ψ (A y) = 0)
    (ps : Fin S.L) (O : S.Order ps) (hψs : ψ (eu ⟨ps, u ps⟩) = 1)
    (pick : Fin S.auxDim → Prop) [DecidablePred pick]
    (hpick : ∀ i, pick i → ψ (eu (S.tauOf u O.pos i)) = 0)
    (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (u p))
    (pk gin hin : ℕ → ℕ) (hpk : ∀ k : Fin S.auxDim, pk k = if pick k then 1 else 0)
    (hgin : ∀ P : Fin S.L, (A (S.ind u) ⟨P, u P⟩).val = gin P.val)
    (hgout : ∀ (P : Fin S.L) (y : S.Letter P), y ≠ 0 → A (S.ind u) ⟨P, u P + y⟩ = 0)
    (hhin : ∀ P : Fin S.L, (ψ (eu ⟨P, u P⟩)).val = hin P.val)
    (hhout : ∀ (P : Fin S.L) (y : S.Letter P), y ≠ 0 → ψ (eu ⟨P, u P + y⟩) = 0) :
    KapNat (S.mkHalf hL u isDual A hA ψ hψ ps O hψs pick hpick) j
      (kapK m S.auxDim j pk (inTab S.L gin pos) (inTab S.L hin pos) (gin ps.val) (isStarN ps.val vl)
        (tinvN S.L rr oo vl pos)) ∧
    SigNat (S.mkHalf hL u isDual A hA ψ hψ ps O hψs pick hpick) j (sigK m S.auxDim j pk (inTab S.L gin pos)) := by
  have hth := mkHalf_theta1 hL u isDual A hA ψ hψ ps O hψs pick hpick
  have hg : ∀ k : Fin S.auxDim, ((S.mkHalf hL u isDual A hA ψ hψ ps O hψs pick hpick).Θ
      (Sum.elim (fun _ => 1) 0) ((S.mkHalf hL u isDual A hA ψ hψ ps O hψs pick hpick).τ k)).val =
      inTab S.L gin pos k := by
    intro k; rw [hth]
    exact tab_of u O pos hpos (A (S.ind u)) gin hgin hgout k
  refine ⟨kapNat_of _ j _ _ _ _ _ _ hpk hg (fun k => ?_) ?_ (fun P l => star_iff vl u hv ps P l)
    (fun k P l hk => tinv_eq rr oo hr ho vl u hv O pos hpos k P l hk), sigNat_of _ j _ _ hpk hg⟩
  · exact tab_of u O pos hpos (fun s => ψ (eu s)) hin hhin hhout k
  · rw [hth]; exact hgin ps

include hr ho in
theorem rectSrc_route (R : S.Rect) (isDual : Bool) (ps : Fin S.L) (hps : ps ≠ R.pt) (O : S.Order ps)
    (hO : ∀ h : 0 < S.L - 1, O.pos ⟨0, h⟩ = R.pt) (dm pt : ℕ)
    (hD : ∀ q : Fin S.L, q ∈ R.D ↔ wbit dm q.val = 1) (hpt : R.pt.val = pt)
    (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (R.v p))
    (hbl : ∀ (P : Fin S.L) (l : S.Letter P), R.blue ⟨P, l⟩ ↔ bl P.val ((bits (S.r P)).loc l) = 1) :
    KapNat (R.srcHalf hL isDual ps hps O hO) j (srcKap m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt ps.val) ∧
    SigNat (R.srcHalf hL isDual ps hps O hO) j (srcSig m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt) := by
  have hpk : ∀ k : Fin S.auxDim, pkSrc S.L S.p₀ rr oo vl bl k = if R.srcPick k then 1 else 0 := by
    intro k
    refine ite2 ?_
    show (k.val = 0 ∨ (S.L - 1 ≤ k.val ∧ R.blue (S.tauOf R.v (fun _ => R.pt) k))) ↔ _
    constructor
    · rintro (h | ⟨hk, hb⟩)
      · exact .inl h
      · exact .inr ⟨hk, (outBlue_iff rr oo hr ho vl R.v hv R.blue bl hbl _ k hk).1 hb⟩
    · rintro (h | ⟨hk, hb⟩)
      · exact .inl h
      · exact .inr ⟨hk, (outBlue_iff rr oo hr ho vl R.v hv R.blue bl hbl _ k hk).2 hb⟩
  exact mkHalf_route hL rr oo hr ho vl pos j R.v isDual _ _ _ _ ps O _ R.srcPick _ hpos hv _ _ _ hpk
    (srcA_in R dm pt hD hpt) (srcA_out R) (fun P => by rw [srcψ_in, hpt]) (srcψ_out R)

include hr ho in
theorem rectDst_route (R : S.Rect) (isDual : Bool) (O : S.Order R.pt)
    (hO : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O.pos k ∉ R.D) (dm pt : ℕ)
    (hD : ∀ q : Fin S.L, q ∈ R.D ↔ wbit dm q.val = 1) (hpt : R.pt.val = pt)
    (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (R.w p))
    (hbl : ∀ (P : Fin S.L) (l : S.Letter P), R.blue ⟨P, l⟩ ↔ bl P.val ((bits (S.r P)).loc l) = 1) :
    KapNat (R.dstHalf hL isDual O hO) j (dstKap m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt) ∧
    SigNat (R.dstHalf hL isDual O hO) j (dstSig m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt) := by
  have hpk : ∀ k : Fin S.auxDim, pkDst S.L S.p₀ dm rr oo vl bl k = if R.dstPick k then 1 else 0 := by
    intro k
    refine ite2 ?_
    show (k.val < R.I.card - 1 ∨ (S.L - 1 ≤ k.val ∧ ¬ R.blue (S.tauOf R.w (fun _ => R.pt) k))) ↔ _
    rw [card_I_eq R dm hD]
    constructor
    · rintro (h | ⟨hk, hb⟩)
      · exact .inl h
      · exact .inr ⟨hk, fun e => hb ((outBlue_iff rr oo hr ho vl R.w hv R.blue bl hbl _ k hk).2 e)⟩
    · rintro (h | ⟨hk, hb⟩)
      · exact .inl h
      · exact .inr ⟨hk, fun e => hb ((outBlue_iff rr oo hr ho vl R.w hv R.blue bl hbl _ k hk).1 e)⟩
  subst hpt
  exact mkHalf_route hL rr oo hr ho vl pos j R.w isDual _ _ _ _ R.pt O _ R.dstPick _ hpos hv _ _ _
    hpk (dstA_in R dm _ hD rfl) (dstA_out R) (dstψ_in R dm _ hD rfl) (dstψ_out R)

include hr ho in
theorem plainSrc_route (R : S.PlainRect) (isDual : Bool) (ps : Fin S.L) (O : S.Order ps)
    (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (R.v p))
    (hbl : ∀ (P : Fin S.L) (l : S.Letter P), R.blue ⟨P, l⟩ ↔ bl P.val ((bits (S.r P)).loc l) = 1) :
    KapNat (R.srcHalf hL isDual ps O) j (plainKap m S.auxDim S.L S.p₀ j rr oo vl pos bl true ps.val) ∧
    SigNat (R.srcHalf hL isDual ps O) j (plainSig m S.auxDim S.L S.p₀ j rr oo vl pos bl true) := by
  have hpk : ∀ k : Fin S.auxDim, pkPlainSrc S.L S.p₀ rr oo vl bl k = if R.srcPick k then 1 else 0 := by
    intro k
    refine ite1 ?_
    show (S.L - 1 ≤ k.val ∧ R.blue (S.tauOf R.v (fun _ => S.p₀) k)) ↔ _
    constructor
    · rintro ⟨hk, hb⟩; exact ⟨hk, (outBlue_iff rr oo hr ho vl R.v hv R.blue bl hbl _ k hk).1 hb⟩
    · rintro ⟨hk, hb⟩; exact ⟨hk, (outBlue_iff rr oo hr ho vl R.v hv R.blue bl hbl _ k hk).2 hb⟩
  exact mkHalf_route hL rr oo hr ho vl pos j R.v isDual _ _ _ _ ps O _ R.srcPick _ hpos hv _ _ _ hpk
    (fun P => by rw [LinearMap.id_apply]; exact ind_in R.v P)
    (fun P y hy => by rw [LinearMap.id_apply]; exact ind_out R.v P y hy) (ψOf_in R.v) (ψOf_out R.v)

include hr ho in
theorem plainDst_route (R : S.PlainRect) (isDual : Bool) (ps : Fin S.L) (O : S.Order ps)
    (hpos : ∀ k : Fin (S.L - 1), (O.pos k).val = pos k.val)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (R.w p))
    (hbl : ∀ (P : Fin S.L) (l : S.Letter P), R.blue ⟨P, l⟩ ↔ bl P.val ((bits (S.r P)).loc l) = 1) :
    KapNat (R.dstHalf hL isDual ps O) j (plainKap m S.auxDim S.L S.p₀ j rr oo vl pos bl false ps.val) ∧
    SigNat (R.dstHalf hL isDual ps O) j (plainSig m S.auxDim S.L S.p₀ j rr oo vl pos bl false) := by
  have hpk : ∀ k : Fin S.auxDim, pkPlainDst S.L S.p₀ rr oo vl bl k = if R.dstPick k then 1 else 0 := by
    intro k
    refine ite1 ?_
    show (S.L - 1 ≤ k.val ∧ ¬ R.blue (S.tauOf R.w (fun _ => S.p₀) k)) ↔ _
    constructor
    · rintro ⟨hk, hb⟩
      exact ⟨hk, fun e => hb ((outBlue_iff rr oo hr ho vl R.w hv R.blue bl hbl _ k hk).2 e)⟩
    · rintro ⟨hk, hb⟩
      exact ⟨hk, fun e => hb ((outBlue_iff rr oo hr ho vl R.w hv R.blue bl hbl _ k hk).1 e)⟩
  exact mkHalf_route hL rr oo hr ho vl pos j R.w isDual _ _ _ _ ps O _ R.dstPick _ hpos hv _ _ _ hpk
    (fun P => by rw [LinearMap.id_apply]; exact ind_in R.w P)
    (fun P y hy => by rw [LinearMap.id_apply]; exact ind_out R.w P y hy) (ψOf_in R.w) (ψOf_out R.w)

end Kinds

/-! ## Route charts of the plan -/

section PlanRoutes
variable (bl : ℕ → ℕ → ℕ) (pos : ℕ → ℕ)

theorem srcRouteOf_none (j : Fin m) : (S.srcRouteOf m f none j).tape =
    AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns (idTab (2 * (m + S.auxDim))) f :=
  idChart_tape S m f

theorem dstRouteOf_none (j : Fin m) : (S.dstRouteOf m f none j).tape =
    AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns (idTab (2 * (m + S.auxDim))) f :=
  idChart_tape S m f

include hr ho in
/-- Source route of query `j` for a red source `v` of a key with `D ≠ univ`. `vl` are the letter
codes of `v`, `bl P l` the blue bit of the key colouring, `pos` the order `srcPos σ`. -/
theorem srcRouteOf_src_tape (v : S.Label) (hU : σ.D ≠ univ) (h : ∃ x : Shape.SrcData S, S.SrcFits B σ v x)
    (j : Fin m) (dm pt ps : ℕ) (hD : ∀ q : Fin S.L, q ∈ σ.D ↔ wbit dm q.val = 1)
    (hpt : (S.ptOf σ).val = pt) (hps : (S.psOf σ).val = ps)
    (hpos : ∀ k : Fin (S.L - 1), (S.srcPos σ k).val = pos k.val)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (v p))
    (hbl : ∀ (P : Fin S.L) (l : S.Letter P), S.blueOf B σ ⟨P, l⟩ ↔ bl P.val ((bits (S.r P)).loc l) = 1) :
    (S.srcRouteOf m f (S.srcHalvesOf B σ v) j).tape = AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
      (Tape.tab (2 ^ (2 * (m + S.auxDim))) fun w =>
        (routeSrcNat m S.auxDim S.L S.p₀ j rr oo
          (srcKap m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt ps)
          (srcKap m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt ps) w,
         routeSignNat m S.auxDim j (srcSig m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt)
          (srcSig m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt) w)) f := by
  obtain ⟨hv', hD', hpt', hb', hps', hO'⟩ := Classical.choose_spec h
  unfold Shape.srcHalvesOf
  rw [if_neg hU, dif_pos h]
  have hps2 : (Classical.choose h).ps.val = ps := by rw [hps', hps]
  subst hps2
  have A := fun b => rectSrc_route (Classical.choose h).hL rr oo hr ho vl bl pos j (Classical.choose h).R b
    (Classical.choose h).ps (Classical.choose h).hps (Classical.choose h).O (Classical.choose h).hO dm pt
    (by rw [hD']; exact hD) (by rw [hpt']; exact hpt) (by rw [hO']; exact hpos) (by rw [hv']; exact hv)
    (fun P l => (hb' _).trans (hbl P l))
  exact srcRoute_tape rr oo hr ho _ _ j _ _ _ _ _ (A false).1 (A true).1 (A false).2 (A true).2

include hr ho in
/-- Destination route of query `j` for a blue destination `w` of a key with `D ≠ univ`;
`pos` is `dstPos σ`, `vl` the letter codes of `w`. -/
theorem dstRouteOf_dst_tape (w : S.Label) (hU : σ.D ≠ univ) (h : ∃ x : Shape.DstData S, S.DstFits B σ w x)
    (j : Fin m) (dm pt : ℕ) (hD : ∀ q : Fin S.L, q ∈ σ.D ↔ wbit dm q.val = 1)
    (hpt : (S.ptOf σ).val = pt) (hpos : ∀ k : Fin (S.L - 1), (S.dstPos σ k).val = pos k.val)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (w p))
    (hbl : ∀ (P : Fin S.L) (l : S.Letter P), S.blueOf B σ ⟨P, l⟩ ↔ bl P.val ((bits (S.r P)).loc l) = 1) :
    (S.dstRouteOf m f (S.dstHalvesOf B σ w) j).tape = AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
      (Tape.tab (2 ^ (2 * (m + S.auxDim))) fun x =>
        (routeDstNat m S.auxDim S.L S.p₀ j rr oo
          (dstKap m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt)
          (dstKap m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt) x,
         routeSignNat m S.auxDim j (dstSig m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt)
          (dstSig m S.auxDim S.L S.p₀ j rr oo vl pos bl dm pt) x)) f := by
  obtain ⟨hw', hD', hpt', hb', -, hO'⟩ := Classical.choose_spec h
  unfold Shape.dstHalvesOf
  rw [if_neg hU, dif_pos h]
  have A := fun b => rectDst_route (Classical.choose h).hL rr oo hr ho vl bl pos j (Classical.choose h).R b
    (Classical.choose h).O (Classical.choose h).hO dm pt
    (by rw [hD']; exact hD) (by rw [hpt']; exact hpt) (by rw [hO']; exact hpos) (by rw [hw']; exact hv)
    (fun P l => (hb' _).trans (hbl P l))
  exact dstRoute_tape rr oo hr ho _ _ j _ _ _ _ _ (A false).1 (A true).1 (A false).2 (A true).2

include hr ho in
/-- Source route of a plain key (`D = univ`); `pos` is `plainPos`. -/
theorem srcRouteOf_plain_tape (v : S.Label) (hU : σ.D = univ)
    (h : ∃ x : Shape.PlainData S, S.PlainSrcFits B σ v x) (j : Fin m) (ps : ℕ) (hps : S.p₀.val = ps)
    (hpos : ∀ k : Fin (S.L - 1), (S.plainPos k).val = pos k.val)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (v p))
    (hbl : ∀ (P : Fin S.L) (l : S.Letter P), S.blueOf B σ ⟨P, l⟩ ↔ bl P.val ((bits (S.r P)).loc l) = 1) :
    (S.srcRouteOf m f (S.srcHalvesOf B σ v) j).tape = AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
      (Tape.tab (2 ^ (2 * (m + S.auxDim))) fun x =>
        (routeSrcNat m S.auxDim S.L S.p₀ j rr oo
          (plainKap m S.auxDim S.L S.p₀ j rr oo vl pos bl true ps)
          (plainKap m S.auxDim S.L S.p₀ j rr oo vl pos bl true ps) x,
         routeSignNat m S.auxDim j (plainSig m S.auxDim S.L S.p₀ j rr oo vl pos bl true)
          (plainSig m S.auxDim S.L S.p₀ j rr oo vl pos bl true) x)) f := by
  obtain ⟨hv', hb', hps', hO'⟩ := Classical.choose_spec h
  unfold Shape.srcHalvesOf
  rw [if_pos hU, dif_pos h]
  have hps2 : (Classical.choose h).ps.val = ps := by rw [hps', hps]
  subst hps2
  have A := fun b => plainSrc_route (Classical.choose h).hL rr oo hr ho vl bl pos j (Classical.choose h).R b
    (Classical.choose h).ps (Classical.choose h).O (by rw [hO']; exact hpos) (by rw [hv']; exact hv)
    (fun P l => (hb' _).trans (hbl P l))
  exact srcRoute_tape rr oo hr ho _ _ j _ _ _ _ _ (A false).1 (A true).1 (A false).2 (A true).2

include hr ho in
/-- Destination route of a plain key (`D = univ`); `pos` is `plainPos`. -/
theorem dstRouteOf_plain_tape (w : S.Label) (hU : σ.D = univ)
    (h : ∃ x : Shape.PlainData S, S.PlainDstFits B σ w x) (j : Fin m) (ps : ℕ) (hps : S.p₀.val = ps)
    (hpos : ∀ k : Fin (S.L - 1), (S.plainPos k).val = pos k.val)
    (hv : ∀ p : Fin S.L, vl p.val = (bits (S.r p)).loc (w p))
    (hbl : ∀ (P : Fin S.L) (l : S.Letter P), S.blueOf B σ ⟨P, l⟩ ↔ bl P.val ((bits (S.r P)).loc l) = 1) :
    (S.dstRouteOf m f (S.dstHalvesOf B σ w) j).tape = AdaptiveDFT.AdaptiveSignedRoutingRAM.liftColumns
      (Tape.tab (2 ^ (2 * (m + S.auxDim))) fun x =>
        (routeDstNat m S.auxDim S.L S.p₀ j rr oo
          (plainKap m S.auxDim S.L S.p₀ j rr oo vl pos bl false ps)
          (plainKap m S.auxDim S.L S.p₀ j rr oo vl pos bl false ps) x,
         routeSignNat m S.auxDim j (plainSig m S.auxDim S.L S.p₀ j rr oo vl pos bl false)
          (plainSig m S.auxDim S.L S.p₀ j rr oo vl pos bl false) x)) f := by
  obtain ⟨hw', hb', hps', hO'⟩ := Classical.choose_spec h
  unfold Shape.dstHalvesOf
  rw [if_pos hU, dif_pos h]
  have hps2 : (Classical.choose h).ps.val = ps := by rw [hps', hps]
  subst hps2
  have A := fun b => plainDst_route (Classical.choose h).hL rr oo hr ho vl bl pos j (Classical.choose h).R b
    (Classical.choose h).ps (Classical.choose h).O (by rw [hO']; exact hpos) (by rw [hw']; exact hv)
    (fun P l => (hb' _).trans (hbl P l))
  exact dstRoute_tape rr oo hr ho _ _ j _ _ _ _ _ (A false).1 (A true).1 (A false).2 (A true).2

end PlanRoutes

/-! ## The blue bit of a colouring -/

/-- Colour bit of letter code `l` at position `P`: `fc P` is the code of the form, `fl P` the flip. -/
def colourNat (rr fc fl : ℕ → ℕ) (P l : ℕ) : ℕ :=
  (∑ b ∈ range (rr P), wbit (fc P) b * wbit l b + fl P) % 2

theorem dot_val {r : ℕ} (x y : Bits r) :
    (dot x y).val = (∑ b ∈ range r, wbit ((bits r).loc x) b * wbit ((bits r).loc y) b) % 2 := by
  unfold dot
  rw [ColumnChart.val_sum, Finset.sum_nat_mod, ← Fin.sum_univ_eq_sum_range
    (fun b => wbit ((bits r).loc x) b * wbit ((bits r).loc y) b)]
  conv_rhs => rw [Finset.sum_nat_mod]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ZMod.val_mul, wbit, wbit, bits_div, bits_div, Nat.mod_mod]

theorem colour_val (c : S.Colouring) (rr fc fl : ℕ → ℕ) (hr : ∀ p : Fin S.L, rr p.val = S.r p)
    (hfc : ∀ p : Fin S.L, fc p.val = (bits (S.r p)).loc (c.form p))
    (hfl : ∀ p : Fin S.L, fl p.val = (c.flip p).val) (P : Fin S.L) (l : S.Letter P) :
    (c.colour P l).val = colourNat rr fc fl P.val ((bits (S.r P)).loc l) := by
  unfold Shape.Colouring.colour colourNat
  rw [ZMod.val_add, dot_val, hfl, hr, hfc]
  generalize ∑ b ∈ range (S.r P), wbit ((bits (S.r P)).loc (c.form P)) b * wbit ((bits (S.r P)).loc l) b = A
  omega

/-- The blue bits of a key, as needed by the route theorems. -/
theorem blueOf_iff (B : S.Banks) (σ : S.Key) (rr fc fl : ℕ → ℕ) (hr : ∀ p : Fin S.L, rr p.val = S.r p)
    (hfc : ∀ p : Fin S.L, fc p.val = (bits (S.r p)).loc ((B.keyColouring σ).form p))
    (hfl : ∀ p : Fin S.L, fl p.val = ((B.keyColouring σ).flip p).val) (P : Fin S.L) (l : S.Letter P) :
    S.blueOf B σ ⟨P, l⟩ ↔ colourNat rr fc fl P.val ((bits (S.r P)).loc l) = 1 := by
  show (B.keyColouring σ).colour P l = 1 ↔ _
  rw [← colour_val _ rr fc fl hr hfc hfl P l]
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact (ZMod.val_injective _) (h.trans rfl)

end
end Multiscale.ChartDigits


