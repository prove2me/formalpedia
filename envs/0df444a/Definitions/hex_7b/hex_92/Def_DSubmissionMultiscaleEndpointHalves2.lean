-- Prove2me | Definitions.hex_7b.hex_92.Def_DSubmissionMultiscaleEndpointHalves2
-- name    : DSubmissionMultiscaleEndpointHalves2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:54:52.876391+00:00
-- url     : https://prove2.me/theorems/7b92c510-711f-59ab-8f76-6b13fde2e2cb
-- title:
--   D module Submission.Multiscale.EndpointHalves
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2
import Definitions.hex_d6.hex_09.Def_DSubmissionMultiscaleLabelFrames2
import Definitions.hex_37.hex_5a.Def_DSubmissionMultiscaleAuxIndex2
import Definitions.hex_46.hex_2c.Def_DSubmissionMultiscaleChart2

set_option autoImplicit false

/-! # The four endpoint halves of a free multiscale rectangle

A rectangle has a difference set `D` (odd), a source `v`, a destination `w`
with `w = v` off `D`, the common symbols `I = {(p, v_p) : p ∉ D}` and a pivot
`t = (p_t, v_{p_t})` with `p_t ∉ D`. `blue` is the rectangle colouring.
The source half is `Θ = src ∘ frame_v` with transformed symbols `H` (blue symbols
outside `I`, plus `t`). The destination half is `Θ = dst ∘ frame_w`, with the
complement `K`. In both, `τ` sends every out-slot axis to its own out
symbol, and the inside axes to the inside symbols except `star`, in a given
order whose prefix carries the residual symbols. The bundle axes are `[0, h)`. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
open Multiscale.EndpointChart
noncomputable section

variable (S : Shape) (hL : Odd S.L)

/-- The source chart as a linear map. -/
def srcLin (I : Finset S.Sym) (t : S.Sym) : Space S.Sym →ₗ[F] Space S.Sym where
  toFun := Chart.src I t
  map_add' := Chart.src_add I t
  map_smul' c α := by
    funext s; simp only [Chart.src, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- The destination chart as a linear map. -/
def dstLin (I : Finset S.Sym) (t : S.Sym) : Space S.Sym →ₗ[F] Space S.Sym where
  toFun := Chart.dst I t
  map_add' := Chart.dst_add I t
  map_smul' c β := by
    funext s; simp only [Chart.dst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp [Finset.mul_sum]

/-- The inside-axis number of an inside slot. -/
theorem inside_lt (q : S.InSlot) : (S.auxIndex (.inr q)).val < S.L - 1 := by
  obtain ⟨p, hp⟩ := q
  rw [S.auxIndex_in p hp]
  have h1 := p.isLt
  have h2 := S.p₀.isLt
  have h3 : p.val ≠ S.p₀.val := fun h => hp (Fin.ext h)
  split_ifs <;> omega

/-- The symbol carried by an aux axis: out-slot axes carry their own out symbol, and
the `k`-th inside axis carries the inside symbol at position `order k`. -/
def tauOf (u : S.Label) (order : Fin (S.L - 1) → Fin S.L) (i : Fin S.auxDim) : S.Sym :=
  match S.auxIndex.symm i with
  | .inl ⟨p, y⟩ => ⟨p, u p + y.1⟩
  | .inr q => ⟨order ⟨(S.auxIndex (.inr q)).val, S.inside_lt q⟩,
      u (order ⟨(S.auxIndex (.inr q)).val, S.inside_lt q⟩)⟩

/-- An order of the inside positions other than `ps`. -/
structure Order (ps : Fin S.L) where
  pos : Fin (S.L - 1) → Fin S.L
  inj : Function.Injective pos
  ne : ∀ k, pos k ≠ ps
  surj : ∀ p, p ≠ ps → ∃ k, pos k = p

/-! ## Helpers on symbols, axes and frames -/

theorem out_ge (x : S.OutSlot) : S.L - 1 ≤ (S.auxIndex (.inl x)).val := by
  obtain ⟨p, y, hy⟩ := x
  rw [S.auxIndex_out p y hy]; omega

theorem out_ne (u : S.Label) {p q : Fin S.L} (y : S.Letter p) (hy : y ≠ 0) :
    (⟨p, u p + y⟩ : S.Sym) ≠ ⟨q, u q⟩ := by
  intro h
  have h1 : p = q := congrArg Sigma.fst h
  subst h1
  exact add_ne_self (u p) y hy ((S.sym_eq_iff _ _).1 h)

theorem mk_eq_iff (u : S.Label) {p q : Fin S.L} :
    (⟨p, u p⟩ : S.Sym) = ⟨q, u q⟩ ↔ p = q := by
  constructor
  · intro h; exact congrArg Sigma.fst h
  · rintro rfl; rfl

theorem char2 {p : Fin S.L} (a b : S.Letter p) : a + (b + a) = b := by
  rw [add_comm b, ← add_assoc, binary_cancel, zero_add]

theorem eq_of_add_eq_zero' {p : Fin S.L} {a b : S.Letter p} (h : a + b = 0) : a = b := by
  have := congrArg (· + b) h
  simpa [add_assoc] using this

theorem tauOf_out (u : S.Label) (order : Fin (S.L - 1) → Fin S.L) (p : Fin S.L)
    (y : {y : S.Letter p // y ≠ 0}) :
    S.tauOf u order (S.auxIndex (.inl ⟨p, y⟩)) = ⟨p, u p + y.1⟩ := by
  simp only [tauOf, Equiv.symm_apply_apply]

theorem tauOf_lt (u : S.Label) (order : Fin (S.L - 1) → Fin S.L) (i : Fin S.auxDim)
    (hi : i.val < S.L - 1) :
    S.tauOf u order i = ⟨order ⟨i.val, hi⟩, u (order ⟨i.val, hi⟩)⟩ := by
  obtain ⟨a, rfl⟩ := S.auxIndex.surjective i
  rcases a with x | q
  · exact absurd hi (not_lt.2 (S.out_ge x))
  · simp only [tauOf, Equiv.symm_apply_apply]

theorem axis_out (i : Fin S.auxDim) (hi : S.L - 1 ≤ i.val) :
    ∃ x : S.OutSlot, S.auxIndex (.inl x) = i := by
  obtain ⟨a, rfl⟩ := S.auxIndex.surjective i
  rcases a with x | q
  · exact ⟨x, rfl⟩
  · exact absurd (S.inside_lt q) (not_lt.2 hi)

theorem axis_in (i : Fin S.auxDim) (hi : i.val < S.L - 1) :
    ∃ q : S.InSlot, S.auxIndex (.inr q) = i := by
  obtain ⟨a, rfl⟩ := S.auxIndex.surjective i
  rcases a with x | q
  · exact absurd hi (not_lt.2 (S.out_ge x))
  · exact ⟨q, rfl⟩

theorem tauOf_out' (u : S.Label) (o o' : Fin (S.L - 1) → Fin S.L) (i : Fin S.auxDim)
    (hi : S.L - 1 ≤ i.val) : S.tauOf u o i = S.tauOf u o' i := by
  obtain ⟨⟨p, y⟩, rfl⟩ := S.axis_out i hi
  rw [tauOf_out, tauOf_out]

/-- The slot images of a frame (primal or dual). -/
def slots (u : S.Label) (isDual : Bool) : S.Act → Space S.Sym :=
  if isDual then S.dualSlot u else S.primalSlot u

def frm (u : S.Label) (isDual : Bool) : Space (Unit ⊕ Fin S.auxDim) →ₗ[F] Space S.Sym :=
  if isDual then (S.frames hL S.auxIndex).dual u else (S.frames hL S.auxIndex).primal u

theorem frm_elim (u : S.Label) (isDual : Bool) (x : Space (Fin S.auxDim)) :
    S.frm hL u isDual (Sum.elim 0 x) = ∑ a : S.Aux, x (S.auxIndex a) • S.slots u isDual (.inr a) := by
  have key : ∀ sl : S.Label → S.Act → Space S.Sym,
      S.frameMap S.auxIndex sl u (Sum.elim 0 x) = ∑ a : S.Aux, x (S.auxIndex a) • sl u (.inr a) := by
    intro sl
    rw [S.frameMap_apply, Fintype.sum_sum_type]
    simp [actEquiv]
  cases isDual
  · exact key S.primalSlot
  · exact key S.dualSlot

theorem slots_out (u : S.Label) (isDual : Bool) (x : S.OutSlot) :
    S.slots u isDual (.inr (.inl x)) = S.unit ⟨x.1, u x.1 + x.2.1⟩ := by
  obtain ⟨p, y⟩ := x
  cases isDual <;> rfl

theorem slots_in_out (u : S.Label) (isDual : Bool) (q : S.InSlot) {p : Fin S.L}
    (y : S.Letter p) (hy : y ≠ 0) : S.slots u isDual (.inr (.inr q)) ⟨p, u p + y⟩ = 0 := by
  have h1 : S.unit ⟨q.1, u q.1⟩ ⟨p, u p + y⟩ = 0 := by
    simp only [unit, eu, (S.out_ne u y hy).symm, ↓reduceIte]
  have h2 : S.unit ⟨S.p₀, u S.p₀⟩ ⟨p, u p + y⟩ = 0 := by
    simp only [unit, eu, (S.out_ne u y hy).symm, ↓reduceIte]
  have h3 : S.ind u ⟨p, u p + y⟩ = 0 := by
    simp only [ind, (add_ne_self (u p) y hy).symm, ↓reduceIte]
  cases isDual
  · show (S.unit ⟨q.1, u q.1⟩ + S.unit ⟨S.p₀, u S.p₀⟩) ⟨p, u p + y⟩ = 0
    rw [Pi.add_apply, h1, h2, add_zero]
  · show (S.ind u + S.unit ⟨q.1, u q.1⟩) ⟨p, u p + y⟩ = 0
    rw [Pi.add_apply, h1, h3, add_zero]

/-- At an out symbol the aux image reads its own out-slot coordinate. -/
theorem frm_at_out (u : S.Label) (isDual : Bool) (x : Space (Fin S.auxDim))
    {p : Fin S.L} (y : S.Letter p) (hy : y ≠ 0) :
    S.frm hL u isDual (Sum.elim 0 x) ⟨p, u p + y⟩ = x (S.auxIndex (.inl ⟨p, ⟨y, hy⟩⟩)) := by
  rw [S.frm_elim hL, Finset.sum_apply, Fintype.sum_sum_type]
  have hin : ∑ q : S.InSlot, (x (S.auxIndex (.inr q)) • S.slots u isDual (.inr (.inr q)))
      ⟨p, u p + y⟩ = 0 := by
    apply Finset.sum_eq_zero; intro q _
    rw [Pi.smul_apply, S.slots_in_out u isDual q y hy, smul_zero]
  rw [hin, add_zero, Finset.sum_eq_single ⟨p, ⟨y, hy⟩⟩]
  · rw [Pi.smul_apply, S.slots_out]; simp [unit, eu]
  · rintro ⟨p', y', hy'⟩ _ hne
    rw [Pi.smul_apply, S.slots_out]
    simp only [unit, eu]
    rw [ite_eq_right_iff.2 (fun h => absurd h ?_), smul_zero]
    intro h
    have h1 : p' = p := congrArg Sigma.fst h
    subst h1
    apply hne
    have := (S.sym_eq_iff _ _).1 h
    have : y' = y := add_left_cancel this
    subst this; rfl
  · simp

/-- At an inside symbol the aux image reads only the inside-slot coordinates. -/
theorem frm_at_in (u : S.Label) (isDual : Bool) (x : Space (Fin S.auxDim))
    (s : S.Sym) (hs : u s.1 = s.2) :
    S.frm hL u isDual (Sum.elim 0 x) s =
      ∑ q : S.InSlot, x (S.auxIndex (.inr q)) * S.slots u isDual (.inr (.inr q)) s := by
  rw [S.frm_elim hL, Finset.sum_apply, Fintype.sum_sum_type]
  have hout : ∑ z : S.OutSlot, (x (S.auxIndex (.inl z)) • S.slots u isDual (.inr (.inl z))) s
      = 0 := by
    apply Finset.sum_eq_zero; rintro ⟨p, y, hy⟩ _
    rw [Pi.smul_apply, S.slots_out]
    obtain ⟨q, l⟩ := s
    simp only at hs; subst hs
    simp only [unit, eu]
    simp only [S.out_ne u y hy, ↓reduceIte, smul_zero]
  rw [hout, zero_add]
  rfl

theorem frm_inside (u : S.Label) (isDual : Bool) (x x' : Space (Fin S.auxDim))
    (hx : ∀ i : Fin S.auxDim, i.val < S.L - 1 → x i = x' i) (s : S.Sym) (hs : u s.1 = s.2) :
    S.frm hL u isDual (Sum.elim 0 x) s = S.frm hL u isDual (Sum.elim 0 x') s := by
  rw [S.frm_at_in hL u isDual x s hs, S.frm_at_in hL u isDual x' s hs]
  exact Finset.sum_congr rfl fun q _ => by rw [hx _ (S.inside_lt q)]

theorem frm_anchor (u : S.Label) :
    (S.frames hL S.auxIndex).primal u (eu (.inl ())) = S.ind u ∧
      (S.frames hL S.auxIndex).dual u (eu (.inl ())) = S.ind u := by
  have key : ∀ sl : S.Label → S.Act → Space S.Sym,
      S.frameMap S.auxIndex sl u (eu (.inl ())) = sl u (.inl ()) := by
    intro sl
    rw [S.frameMap_apply, Fintype.sum_sum_type]
    simp [actEquiv, eu]
  exact ⟨key S.primalSlot, key S.dualSlot⟩

theorem sum_inside_eq_dot (u : S.Label) (y : Space S.Sym) :
    (∑ p : Fin S.L, y ⟨p, u p⟩) = dot (S.ind u) y := by
  unfold dot ind
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (u p)]
  · simp
  · intro l _ hl; simp [Ne.symm hl]
  · simp

theorem frm_sum_inside (u : S.Label) (isDual : Bool) (x : Space (Fin S.auxDim)) :
    (∑ p : Fin S.L, S.frm hL u isDual (Sum.elim 0 x) ⟨p, u p⟩) = 0 := by
  rw [S.sum_inside_eq_dot]
  have hP := (S.frm_anchor hL u).1
  have hD := (S.frm_anchor hL u).2
  cases isDual
  · show dot (S.ind u) ((S.frames hL S.auxIndex).primal u (Sum.elim 0 x)) = 0
    rw [dot_symm, ← hD, (S.frames hL S.auxIndex).pairing, dot_eu_right]; rfl
  · show dot (S.ind u) ((S.frames hL S.auxIndex).dual u (Sum.elim 0 x)) = 0
    rw [← hP, (S.frames hL S.auxIndex).pairing, dot_eu_left]; rfl

theorem frm_inj (u : S.Label) (isDual : Bool) : Function.Injective (S.frm hL u isDual) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  funext i
  cases isDual
  · have := (S.frames hL S.auxIndex).pairing u x (eu i)
    change (S.frames hL S.auxIndex).primal u x = 0 at hx
    rw [hx, dot_zero_left, dot_eu_right] at this
    exact this.symm
  · have := (S.frames hL S.auxIndex).pairing u (eu i) x
    change (S.frames hL S.auxIndex).dual u x = 0 at hx
    rw [hx, dot_eu_left] at this
    simpa [dot] using this.symm

theorem tauOf_inj (u : S.Label) {ps : Fin S.L} (O : S.Order ps) :
    Function.Injective (S.tauOf u O.pos) := by
  intro i j h
  obtain ⟨a, rfl⟩ := S.auxIndex.surjective i
  obtain ⟨b, rfl⟩ := S.auxIndex.surjective j
  congr 1
  rcases a with ⟨p, y, hy⟩ | q <;> rcases b with ⟨p', y', hy'⟩ | q'
  · rw [tauOf_out, tauOf_out] at h
    have h1 : p = p' := congrArg Sigma.fst h
    subst h1
    have := (S.sym_eq_iff _ _).1 h
    have : y = y' := add_left_cancel this
    subst this; rfl
  · rw [tauOf_out, S.tauOf_lt u O.pos _ (S.inside_lt q')] at h
    exact absurd h (S.out_ne u y hy)
  · rw [tauOf_out, S.tauOf_lt u O.pos _ (S.inside_lt q)] at h
    exact absurd h.symm (S.out_ne u y' hy')
  · rw [S.tauOf_lt u O.pos _ (S.inside_lt q), S.tauOf_lt u O.pos _ (S.inside_lt q')] at h
    have h1 := O.inj ((S.mk_eq_iff u).1 h)
    have h3 := congrArg Fin.val h1
    have h2 : S.auxIndex (.inr q) = S.auxIndex (.inr q') := Fin.ext h3
    exact S.auxIndex.injective h2

theorem tauOf_ne (u : S.Label) {ps : Fin S.L} (O : S.Order ps) (i : Fin S.auxDim) :
    S.tauOf u O.pos i ≠ ⟨ps, u ps⟩ := by
  obtain ⟨a, rfl⟩ := S.auxIndex.surjective i
  rcases a with ⟨p, y, hy⟩ | q
  · rw [tauOf_out]; exact S.out_ne u y hy
  · rw [S.tauOf_lt u O.pos _ (S.inside_lt q)]
    exact fun h => O.ne _ ((S.mk_eq_iff u).1 h)

theorem lt_auxDim (k : ℕ) (hk : k < S.L - 1) : k < S.auxDim := by
  unfold auxDim; omega

theorem tauOf_surj (u : S.Label) {ps : Fin S.L} (O : S.Order ps) (s : S.Sym)
    (hs : s ≠ ⟨ps, u ps⟩) : ∃ i, S.tauOf u O.pos i = s := by
  obtain ⟨p, l⟩ := s
  by_cases hl : l = u p
  · subst hl
    have hp : p ≠ ps := fun h => hs (by subst h; rfl)
    obtain ⟨k, hk⟩ := O.surj p hp
    refine ⟨⟨k.val, S.lt_auxDim k.val k.isLt⟩, ?_⟩
    rw [S.tauOf_lt u O.pos _ k.isLt]
    subst hk; rfl
  · have hy : l + u p ≠ 0 := fun h => hl (eq_of_add_eq_zero' S h)
    refine ⟨S.auxIndex (.inl ⟨p, ⟨l + u p, hy⟩⟩), ?_⟩
    rw [tauOf_out]
    simp only [char2]

/-- The generic endpoint half of a label. -/
def mkHalf (u : S.Label) (isDual : Bool) (A : Space S.Sym →ₗ[F] Space S.Sym)
    (hA : Function.Injective A) (ψ : Space S.Sym →ₗ[F] F)
    (hψ : ∀ y : Space S.Sym, (∑ p : Fin S.L, y ⟨p, u p⟩) = 0 → ψ (A y) = 0)
    (ps : Fin S.L) (O : S.Order ps) (hψs : ψ (eu ⟨ps, u ps⟩) = 1)
    (pick : Fin S.auxDim → Prop) [DecidablePred pick]
    (hpick : ∀ i, pick i → ψ (eu (S.tauOf u O.pos i)) = 0) : Half S.Sym S.auxDim where
  Θ := A.comp (if isDual then (S.frames hL S.auxIndex).dual u else (S.frames hL S.auxIndex).primal u)
  inj := hA.comp (S.frm_inj hL u isDual)
  τ := S.tauOf u O.pos
  τinj := S.tauOf_inj u O
  star := ⟨ps, u ps⟩
  τne := S.tauOf_ne u O
  τsurj := S.tauOf_surj u O
  ψ := ψ
  ψΘ x := hψ _ (S.frm_sum_inside hL u isDual x)
  ψstar := hψs
  pick := pick
  ψpick := hpick

/-! ## The rectangle -/

/-- Data of a free rectangle with a nonempty common set, seen from one source
and one destination label. -/
structure Rect where
  D : Finset (Fin S.L)
  v : S.Label
  w : S.Label
  pt : Fin S.L
  blue : S.Sym → Prop
  [dec : DecidablePred blue]
  hD : Odd D.card
  hpt : pt ∉ D
  agree : ∀ p ∉ D, w p = v p
  srcRed : ∀ p ∈ D, ¬ blue ⟨p, v p⟩
  dstBlue : ∀ p ∈ D, blue ⟨p, w p⟩

attribute [instance] Rect.dec

variable {S}

namespace Rect
variable (R : S.Rect)

def I : Finset S.Sym := univ.filter fun s => s.1 ∉ R.D ∧ R.v s.1 = s.2
def t : S.Sym := ⟨R.pt, R.v R.pt⟩

/-- Source transformed symbols `H`. -/
def inH (s : S.Sym) : Prop := s = R.t ∨ (R.blue s ∧ s ∉ R.I)

instance : DecidablePred R.inH := fun _ => Classical.dec _

/-- Source functional: the inside symbols of `v` except the pivot. -/
def ψsrc : Space S.Sym →ₗ[F] F where
  toFun c := ∑ p ∈ univ.erase R.pt, c ⟨p, R.v p⟩
  map_add' c d := by simp only [Pi.add_apply, sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]

/-- Destination functional: the pivot plus the inside symbols of `w` on `D`. -/
def ψdst : Space S.Sym →ₗ[F] F where
  toFun c := c R.t + ∑ p ∈ R.D, c ⟨p, R.w p⟩
  map_add' c d := by simp only [Pi.add_apply, sum_add_distrib]; ring
  map_smul' a c := by simp [mul_sum, mul_add]

/-- Source picks: the bundle axis 0 and the blue out-slot axes. -/
def srcPick (i : Fin S.auxDim) : Prop :=
  i.val = 0 ∨ (S.L - 1 ≤ i.val ∧ R.blue (S.tauOf R.v (fun _ => R.pt) i))

/-- Destination picks: the bundle axes `[0, |I|-1)` and the red out-slot axes. -/
def dstPick (i : Fin S.auxDim) : Prop :=
  i.val < R.I.card - 1 ∨ (S.L - 1 ≤ i.val ∧ ¬ R.blue (S.tauOf R.w (fun _ => R.pt) i))

instance : DecidablePred R.srcPick := fun _ => Classical.dec _
instance : DecidablePred R.dstPick := fun _ => Classical.dec _

/-! ### Helpers for the rectangle -/

theorem mem_I {s : S.Sym} : s ∈ R.I ↔ s.1 ∉ R.D ∧ R.v s.1 = s.2 := by simp [I]

theorem mem_I_mk (p : Fin S.L) : (⟨p, R.v p⟩ : S.Sym) ∈ R.I ↔ p ∉ R.D := by simp [I]

theorem t_mem : R.t ∈ R.I := (R.mem_I_mk R.pt).2 R.hpt

theorem t_eq_w : R.t = ⟨R.pt, R.w R.pt⟩ := by unfold t; rw [R.agree R.pt R.hpt]

theorem w_of_mem_I {z : S.Sym} (hz : z ∈ R.I) : R.w z.1 = z.2 := by
  have := R.mem_I.1 hz; rw [R.agree _ this.1]; exact this.2

theorem I_eq : R.I = R.Dᶜ.image (fun p => (⟨p, R.v p⟩ : S.Sym)) := by
  ext ⟨q, l⟩
  rw [R.mem_I, mem_image]
  constructor
  · rintro ⟨hq, h⟩
    simp only at hq h
    subst h; exact ⟨q, mem_compl.2 hq, rfl⟩
  · rintro ⟨p, hp, h⟩
    have h1 : p = q := congrArg Sigma.fst h
    subst h1
    exact ⟨mem_compl.1 hp, (S.sym_eq_iff _ _).1 h⟩

theorem card_I : R.I.card = R.Dᶜ.card := by
  rw [R.I_eq, card_image_of_injective _ (fun a b h => (S.mk_eq_iff R.v).1 h)]

theorem card_I_le : R.I.card ≤ S.L := by
  rw [R.card_I]
  have := card_le_univ R.Dᶜ
  rwa [Fintype.card_fin] at this

theorem two_le (R : S.Rect) : 2 ≤ S.L := by
  have h1 : 0 < R.D.card := R.hD.pos
  have h2 := card_insert_of_notMem R.hpt
  have h3 := card_le_univ (insert R.pt R.D)
  rw [Fintype.card_fin] at h3; omega

theorem odd_cast {n : ℕ} (h : Odd n) : (n : F) = 1 := by
  obtain ⟨k, rfl⟩ := h
  push_cast; rw [show (2 : F) = 0 from rfl]; simp

include hL in
theorem odd_erase : Odd (R.Dᶜ.erase R.pt).card := by
  have hm : R.pt ∈ R.Dᶜ := mem_compl.2 R.hpt
  rw [card_erase_of_mem hm]
  have h1 : 0 < R.Dᶜ.card := card_pos.2 ⟨_, hm⟩
  have h2 : R.Dᶜ.card = S.L - R.D.card := by rw [card_compl, Fintype.card_fin]
  have h3 := card_le_univ R.D
  rw [Fintype.card_fin] at h3
  obtain ⟨a, ha⟩ := hL
  obtain ⟨b, hb⟩ := R.hD
  exact ⟨a - b - 1, by omega⟩

theorem out_notin_I_v {p : Fin S.L} (y : S.Letter p) (hy : y ≠ 0) :
    (⟨p, R.v p + y⟩ : S.Sym) ∉ R.I := by
  intro h
  exact add_ne_self (R.v p) y hy ((R.mem_I.1 h).2.symm)

theorem out_notin_I_w {p : Fin S.L} (y : S.Letter p) (hy : y ≠ 0) :
    (⟨p, R.w p + y⟩ : S.Sym) ∉ R.I := by
  intro h
  have := R.mem_I.1 h
  rw [R.agree _ this.1] at h
  exact R.out_notin_I_v y hy h

theorem src_src (α : Space S.Sym) : Chart.src R.I R.t (Chart.src R.I R.t α) = α := by
  funext s
  simp only [Chart.src]
  by_cases h : s ∈ R.I ∧ s ≠ R.t
  · simp only [h, ne_eq, not_true_eq_false, and_false, ↓reduceIte, not_false_eq_true, and_self]
    rw [add_assoc, cancel, add_zero]
  · simp only [h, ↓reduceIte]

theorem srcLin_inj : Function.Injective (S.srcLin R.I R.t) :=
  Function.LeftInverse.injective (g := S.srcLin R.I R.t) R.src_src

include hL in
theorem src_hψ : ∀ y : Space S.Sym, (∑ p : Fin S.L, y ⟨p, R.v p⟩) = 0 →
    R.ψsrc (S.srcLin R.I R.t y) = 0 := by
  intro y hy
  show ∑ p ∈ univ.erase R.pt, Chart.src R.I R.t y ⟨p, R.v p⟩ = 0
  have h1 : ∀ p ∈ univ.erase R.pt, Chart.src R.I R.t y ⟨p, R.v p⟩ =
      y ⟨p, R.v p⟩ + if p ∈ R.Dᶜ.erase R.pt then y R.t else 0 := by
    intro p hp
    have hne : p ≠ R.pt := ne_of_mem_erase hp
    have hne' : (⟨p, R.v p⟩ : S.Sym) ≠ R.t := fun h => hne ((S.mk_eq_iff R.v).1 h)
    by_cases hD : p ∈ R.D
    · have : (⟨p, R.v p⟩ : S.Sym) ∉ R.I := fun h => (R.mem_I_mk p).1 h hD
      simp [Chart.src, this, hD]
    · have : (⟨p, R.v p⟩ : S.Sym) ∈ R.I := (R.mem_I_mk p).2 hD
      simp [Chart.src, this, hD, hne, hne']
  rw [sum_congr rfl h1, sum_add_distrib, sum_ite_mem,
    inter_eq_right.2 (erase_subset_erase _ (subset_univ _)), sum_const, nsmul_eq_mul,
    odd_cast (R.odd_erase hL), one_mul]
  have := sum_erase_add univ (fun p => y ⟨p, R.v p⟩) (mem_univ R.pt)
  exact this.trans hy

theorem src_hψs (ps : Fin S.L) (hps : ps ≠ R.pt) : R.ψsrc (eu ⟨ps, R.v ps⟩) = 1 := by
  show ∑ p ∈ univ.erase R.pt, eu (⟨ps, R.v ps⟩ : S.Sym) ⟨p, R.v p⟩ = 1
  simp [eu, S.mk_eq_iff R.v, hps]

theorem src_tau_zero {ps : Fin S.L} (O : S.Order ps)
    (hO : ∀ h : 0 < S.L - 1, O.pos ⟨0, h⟩ = R.pt) (i : Fin S.auxDim) (h0 : i.val = 0) :
    S.tauOf R.v O.pos i = R.t := by
  have h2 := R.two_le
  have hlt : i.val < S.L - 1 := by omega
  rw [S.tauOf_lt R.v O.pos i hlt]
  have : O.pos ⟨i.val, hlt⟩ = R.pt := by
    rw [show (⟨i.val, hlt⟩ : Fin (S.L - 1)) = ⟨0, by omega⟩ from Fin.ext h0]
    exact hO _
  rw [this]; rfl

theorem src_hpick {ps : Fin S.L} (O : S.Order ps)
    (hO : ∀ h : 0 < S.L - 1, O.pos ⟨0, h⟩ = R.pt) :
    ∀ i, R.srcPick i → R.ψsrc (eu (S.tauOf R.v O.pos i)) = 0 := by
  rintro i (h0 | ⟨hi, -⟩)
  · rw [R.src_tau_zero O hO i h0]
    show ∑ p ∈ univ.erase R.pt, eu (⟨R.pt, R.v R.pt⟩ : S.Sym) ⟨p, R.v p⟩ = 0
    simp [eu, S.mk_eq_iff R.v]
  · obtain ⟨⟨p, y, hy⟩, rfl⟩ := S.axis_out i hi
    rw [tauOf_out]
    show ∑ q ∈ univ.erase R.pt, eu (⟨p, R.v p + y⟩ : S.Sym) ⟨q, R.v q⟩ = 0
    exact sum_eq_zero fun q _ => by simp [eu, S.out_ne R.v y hy]

theorem dstLin_inj : Function.Injective (S.dstLin R.I R.t) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro β hβ
  have hβ' : ∀ s, Chart.dst R.I R.t β s = 0 := fun s => congrFun hβ s
  have hoff : ∀ s, s ≠ R.t → β s = 0 := fun s hs => by
    have := hβ' s; simpa [Chart.dst, hs] using this
  funext s
  by_cases hs : s = R.t
  · rw [hs]
    have h := hβ' R.t
    simp only [Chart.dst, ↓reduceIte] at h
    rw [← add_sum_erase R.I β R.t_mem,
      sum_eq_zero (fun u hu => hoff u (ne_of_mem_erase hu)), add_zero] at h
    exact h
  · exact hoff s hs

theorem D_ne_t {p : Fin S.L} (hp : p ∈ R.D) : (⟨p, R.w p⟩ : S.Sym) ≠ R.t := by
  rw [R.t_eq_w]
  intro h
  exact R.hpt (((S.mk_eq_iff R.w).1 h) ▸ hp)

theorem dst_hψ : ∀ y : Space S.Sym, (∑ p : Fin S.L, y ⟨p, R.w p⟩) = 0 →
    R.ψdst (S.dstLin R.I R.t y) = 0 := by
  intro y hy
  show Chart.dst R.I R.t y R.t + ∑ p ∈ R.D, Chart.dst R.I R.t y ⟨p, R.w p⟩ = 0
  have h1 : Chart.dst R.I R.t y R.t = ∑ p ∈ R.Dᶜ, y ⟨p, R.w p⟩ := by
    simp only [Chart.dst, ↓reduceIte]
    rw [R.I_eq, sum_image (fun a _ b _ h => (S.mk_eq_iff R.v).1 h)]
    exact sum_congr rfl fun p hp => by rw [R.agree p (mem_compl.1 hp)]
  have h2 : ∑ p ∈ R.D, Chart.dst R.I R.t y ⟨p, R.w p⟩ = ∑ p ∈ R.D, y ⟨p, R.w p⟩ :=
    sum_congr rfl fun p hp => by simp [Chart.dst, R.D_ne_t hp]
  rw [h1, h2, sum_compl_add_sum]
  exact hy

theorem dst_hψs : R.ψdst (eu ⟨R.pt, R.w R.pt⟩) = 1 := by
  show eu (⟨R.pt, R.w R.pt⟩ : S.Sym) R.t + ∑ p ∈ R.D, eu (⟨R.pt, R.w R.pt⟩ : S.Sym) ⟨p, R.w p⟩ = 1
  rw [R.t_eq_w]
  simp [eu, S.mk_eq_iff R.w, R.hpt]

theorem dst_hpick (O : S.Order R.pt)
    (hO : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O.pos k ∉ R.D) :
    ∀ i, R.dstPick i → R.ψdst (eu (S.tauOf R.w O.pos i)) = 0 := by
  rintro i (h | ⟨hi, -⟩)
  · have := R.card_I_le
    have hlt : i.val < S.L - 1 := by omega
    rw [S.tauOf_lt R.w O.pos i hlt]
    have hq := hO ⟨i.val, hlt⟩ h
    have hq' := O.ne ⟨i.val, hlt⟩
    show eu (⟨O.pos ⟨i.val, hlt⟩, R.w (O.pos ⟨i.val, hlt⟩)⟩ : S.Sym) R.t +
      ∑ p ∈ R.D, eu (⟨O.pos ⟨i.val, hlt⟩, R.w (O.pos ⟨i.val, hlt⟩)⟩ : S.Sym) ⟨p, R.w p⟩ = 0
    rw [R.t_eq_w]
    simp [eu, S.mk_eq_iff R.w, hq', hq]
  · obtain ⟨⟨p, y, hy⟩, rfl⟩ := S.axis_out i hi
    rw [tauOf_out]
    show eu (⟨p, R.w p + y⟩ : S.Sym) R.t + ∑ q ∈ R.D, eu (⟨p, R.w p + y⟩ : S.Sym) ⟨q, R.w q⟩ = 0
    rw [R.t_eq_w]
    simp [eu, S.out_ne R.w y hy]

theorem prefix_surj (O' : S.Order R.pt)
    (hO' : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O'.pos k ∉ R.D)
    (p : Fin S.L) (hp : p ∉ R.D) (hpt : p ≠ R.pt) :
    ∃ k : Fin (S.L - 1), k.val < R.I.card - 1 ∧ O'.pos k = p := by
  have hm : R.I.card - 1 ≤ S.L - 1 := by have := R.card_I_le; omega
  let f : Fin (R.I.card - 1) → Fin S.L := fun j => O'.pos (Fin.castLE hm j)
  have hf : Function.Injective f := fun a b h => Fin.castLE_injective hm (O'.inj h)
  have hsub : univ.image f ⊆ R.Dᶜ.erase R.pt := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := mem_image.1 hq
    exact mem_erase.2 ⟨O'.ne _, mem_compl.2 (hO' _ j.isLt)⟩
  have hcard : (R.Dᶜ.erase R.pt).card ≤ (univ.image f).card := by
    rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin,
      card_erase_of_mem (mem_compl.2 R.hpt), R.card_I]
  have heq := eq_of_subset_of_card_le hsub hcard
  have hpm : p ∈ univ.image f := heq ▸ mem_erase.2 ⟨hpt, mem_compl.2 hp⟩
  obtain ⟨j, _, hj⟩ := mem_image.1 hpm
  exact ⟨Fin.castLE hm j, j.isLt, hj⟩

/-- Source half. The order starts with the pivot position; `ps ≠ p_t`. -/
def srcHalf (isDual : Bool) (ps : Fin S.L) (hps : ps ≠ R.pt) (O : S.Order ps)
    (hO : ∀ h : 0 < S.L - 1, O.pos ⟨0, h⟩ = R.pt) : Half S.Sym S.auxDim :=
  S.mkHalf hL R.v isDual (S.srcLin R.I R.t) R.srcLin_inj R.ψsrc (R.src_hψ hL) ps O
    (R.src_hψs ps hps) R.srcPick (R.src_hpick O hO)

/-- Destination half. The order lists the positions of `I ∖ t` first; star is the pivot. -/
def dstHalf (isDual : Bool) (O : S.Order R.pt)
    (hO : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O.pos k ∉ R.D) : Half S.Sym S.auxDim :=
  S.mkHalf hL R.w isDual (S.dstLin R.I R.t) R.dstLin_inj R.ψdst R.dst_hψ R.pt O
    R.dst_hψs R.dstPick (R.dst_hpick O hO)

/-! ## Properties used by the composite -/

variable (isDual : Bool) (ps : Fin S.L) (hps : ps ≠ R.pt) (O : S.Order ps)
  (hO : ∀ h : 0 < S.L - 1, O.pos ⟨0, h⟩ = R.pt) (O' : S.Order R.pt)
  (hO' : ∀ k : Fin (S.L - 1), k.val < R.I.card - 1 → O'.pos k ∉ R.D)

theorem src_inT (s : S.Sym) : (R.srcHalf hL isDual ps hps O hO).inT s ↔ R.inH s := by
  show (∃ i, R.srcPick i ∧ S.tauOf R.v O.pos i = s) ↔ R.inH s
  have h2 := R.two_le
  constructor
  · rintro ⟨i, h0 | ⟨hi, hb⟩, rfl⟩
    · exact Or.inl (R.src_tau_zero O hO i h0)
    · right
      rw [S.tauOf_out' R.v (fun _ => R.pt) O.pos i hi] at hb
      refine ⟨hb, ?_⟩
      obtain ⟨⟨p, y, hy⟩, rfl⟩ := S.axis_out i hi
      rw [tauOf_out]; exact R.out_notin_I_v y hy
  · rintro (rfl | ⟨hb, hI⟩)
    · exact ⟨⟨0, S.lt_auxDim 0 (by omega)⟩, Or.inl rfl, R.src_tau_zero O hO _ rfl⟩
    · obtain ⟨p, l⟩ := s
      have hl : l ≠ R.v p := by
        intro hl; subst hl
        have hpD : p ∈ R.D := by
          by_contra h; exact hI ((R.mem_I_mk p).2 h)
        exact R.srcRed p hpD hb
      have hy : l + R.v p ≠ 0 := fun h => hl (eq_of_add_eq_zero' S h)
      refine ⟨S.auxIndex (.inl ⟨p, ⟨l + R.v p, hy⟩⟩), Or.inr ⟨S.out_ge _, ?_⟩, ?_⟩
      · rw [tauOf_out]; simp only [S.char2]; exact hb
      · rw [tauOf_out]; simp only [S.char2]

theorem dst_inT (s : S.Sym) : (R.dstHalf hL isDual O' hO').inT s ↔ ¬ R.inH s := by
  show (∃ i, R.dstPick i ∧ S.tauOf R.w O'.pos i = s) ↔ ¬ R.inH s
  have hIL := R.card_I_le
  unfold inH
  constructor
  · rintro ⟨i, h | ⟨hi, hb⟩, rfl⟩
    · have hlt : i.val < S.L - 1 := by omega
      rw [S.tauOf_lt R.w O'.pos i hlt]
      have hq := hO' ⟨i.val, hlt⟩ h
      have hq' := O'.ne ⟨i.val, hlt⟩
      rw [R.t_eq_w]
      rintro (h1 | ⟨_, h2⟩)
      · exact hq' ((S.mk_eq_iff R.w).1 h1)
      · apply h2; rw [R.agree _ hq]; exact (R.mem_I_mk _).2 hq
    · rw [S.tauOf_out' R.w (fun _ => R.pt) O'.pos i hi] at hb
      obtain ⟨⟨p, y, hy⟩, rfl⟩ := S.axis_out i hi
      rw [tauOf_out] at hb ⊢
      rintro (h1 | ⟨h2, _⟩)
      · rw [R.t_eq_w] at h1; exact S.out_ne R.w y hy h1
      · exact hb h2
  · intro hn
    obtain ⟨hst, hbI'⟩ := not_or.1 hn
    have hbI : R.blue s → s ∈ R.I := fun hb => Classical.byContradiction fun h => hbI' ⟨hb, h⟩
    obtain ⟨p, l⟩ := s
    by_cases hl : l = R.w p
    · subst hl
      have hpD : p ∉ R.D := fun hpD => (R.mem_I.1 (hbI (R.dstBlue p hpD))).1 hpD
      have hpt : p ≠ R.pt := fun h => hst (by rw [R.t_eq_w, h])
      obtain ⟨k, hk, hkp⟩ := R.prefix_surj O' hO' p hpD hpt
      refine ⟨⟨k.val, S.lt_auxDim _ k.isLt⟩, Or.inl hk, ?_⟩
      rw [S.tauOf_lt R.w O'.pos _ k.isLt]; subst hkp; rfl
    · have hy : l + R.w p ≠ 0 := fun h => hl (eq_of_add_eq_zero' S h)
      have hnb : ¬ R.blue ⟨p, l⟩ := by
        intro hb
        have := R.mem_I.1 (hbI hb)
        exact hl (by rw [R.agree p this.1]; exact this.2.symm)
      refine ⟨S.auxIndex (.inl ⟨p, ⟨l + R.w p, hy⟩⟩), Or.inr ⟨S.out_ge _, ?_⟩, ?_⟩
      · rw [tauOf_out]; simp only [S.char2]; exact hnb
      · rw [tauOf_out]; simp only [S.char2]

/-- Out-slot axes are kept by both charts. -/
theorem src_e_out (x : Space (Fin S.auxDim)) (i : Fin S.auxDim) (hi : S.L - 1 ≤ i.val) :
    (R.srcHalf hL isDual ps hps O hO).e x i = x i := by
  obtain ⟨⟨p, y, hy⟩, rfl⟩ := S.axis_out i hi
  show Chart.src R.I R.t (S.frm hL R.v isDual (Sum.elim 0 x))
    (S.tauOf R.v O.pos (S.auxIndex (.inl ⟨p, ⟨y, hy⟩⟩))) = _
  rw [tauOf_out, Chart.src_out _ _ _ (R.out_notin_I_v y hy), S.frm_at_out hL R.v isDual x y hy]

theorem dst_e_out (x : Space (Fin S.auxDim)) (i : Fin S.auxDim) (hi : S.L - 1 ≤ i.val) :
    (R.dstHalf hL isDual O' hO').e x i = x i := by
  obtain ⟨⟨p, y, hy⟩, rfl⟩ := S.axis_out i hi
  show Chart.dst R.I R.t (S.frm hL R.w isDual (Sum.elim 0 x))
    (S.tauOf R.w O'.pos (S.auxIndex (.inl ⟨p, ⟨y, hy⟩⟩))) = _
  rw [tauOf_out, Chart.dst_out _ _ R.t_mem _ (R.out_notin_I_w y hy),
    S.frm_at_out hL R.w isDual x y hy]

/-- Inside coordinates of both charts ignore the out-slot axes. -/
theorem src_e_inside (x x' : Space (Fin S.auxDim))
    (hx : ∀ i : Fin S.auxDim, i.val < S.L - 1 → x i = x' i) (i : Fin S.auxDim) (hi : i.val < S.L - 1) :
    (R.srcHalf hL isDual ps hps O hO).e x i = (R.srcHalf hL isDual ps hps O hO).e x' i := by
  show Chart.src R.I R.t (S.frm hL R.v isDual (Sum.elim 0 x)) (S.tauOf R.v O.pos i) =
    Chart.src R.I R.t (S.frm hL R.v isDual (Sum.elim 0 x')) (S.tauOf R.v O.pos i)
  rw [S.tauOf_lt R.v O.pos i hi]
  have h := S.frm_inside hL R.v isDual x x' hx
  simp only [Chart.src]
  rw [h ⟨O.pos ⟨i.val, hi⟩, R.v (O.pos ⟨i.val, hi⟩)⟩ rfl, h R.t rfl]

theorem dst_e_inside (x x' : Space (Fin S.auxDim))
    (hx : ∀ i : Fin S.auxDim, i.val < S.L - 1 → x i = x' i) (i : Fin S.auxDim) (hi : i.val < S.L - 1) :
    (R.dstHalf hL isDual O' hO').e x i = (R.dstHalf hL isDual O' hO').e x' i := by
  show Chart.dst R.I R.t (S.frm hL R.w isDual (Sum.elim 0 x)) (S.tauOf R.w O'.pos i) =
    Chart.dst R.I R.t (S.frm hL R.w isDual (Sum.elim 0 x')) (S.tauOf R.w O'.pos i)
  rw [S.tauOf_lt R.w O'.pos i hi]
  have h := S.frm_inside hL R.w isDual x x' hx
  have hs : ∑ z ∈ R.I, S.frm hL R.w isDual (Sum.elim 0 x) z =
      ∑ z ∈ R.I, S.frm hL R.w isDual (Sum.elim 0 x') z :=
    sum_congr rfl fun z hz => h z (R.w_of_mem_I hz)
  simp only [Chart.dst]
  rw [hs, h ⟨O'.pos ⟨i.val, hi⟩, R.w (O'.pos ⟨i.val, hi⟩)⟩ rfl]

end Rect
end
end Multiscale.Shape


