-- Prove2me | Definitions.hex_43.hex_0d.Def_DSubmissionMultiscaleEndpointPlain2
-- name    : DSubmissionMultiscaleEndpointPlain2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:57:54.837929+00:00
-- url     : https://prove2.me/theorems/430d1525-ae06-5fac-a7b4-d11901d52f4c
-- title:
--   D module Submission.Multiscale.EndpointPlain
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7b.hex_92.Def_DSubmissionMultiscaleEndpointHalves2
import Definitions.hex_1c.hex_d9.Def_DSubmissionMultiscaleEndpointChart2

set_option autoImplicit false

/-! # Endpoint halves of a rectangle without common symbols

When the difference set is every position, the source and the destination
share no symbol. The rectangle uses the plain chart: the source transforms
the blue symbols (all out symbols of `v`, since every `v_p` is red), the
destination the red ones (all out symbols of `w`, since every `w_p` is blue).
Both bundle widths are zero. -/

namespace Multiscale.Shape
open OAI.PowerSaving.Binary Finset
open Multiscale.EndpointChart
noncomputable section

variable {S : Shape} (hL : Odd S.L)

/-- A rectangle with `D` = all positions, seen from one source and one destination. -/
structure PlainRect (S : Shape) where
  v : S.Label
  w : S.Label
  blue : S.Sym → Prop
  [dec : DecidablePred blue]
  differ : ∀ p, w p ≠ v p
  srcRed : ∀ p, ¬ blue ⟨p, v p⟩
  dstBlue : ∀ p, blue ⟨p, w p⟩

attribute [instance] PlainRect.dec

namespace PlainRect
variable (R : PlainRect S)

/-- The even-weight functional of a label. -/
def ψOf (u : S.Label) : Space S.Sym →ₗ[F] F where
  toFun c := ∑ p, c ⟨p, u p⟩
  map_add' c d := by simp only [Pi.add_apply, sum_add_distrib]
  map_smul' a c := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]

theorem ψOf_eu_mk (u : S.Label) (ps : Fin S.L) : ψOf u (eu ⟨ps, u ps⟩) = 1 := by
  show ∑ p, eu (⟨ps, u ps⟩ : S.Sym) ⟨p, u p⟩ = 1
  simp [eu, S.mk_eq_iff u]

theorem ψOf_pick (u : S.Label) (o : Fin (S.L - 1) → Fin S.L) (i : Fin S.auxDim)
    (hi : S.L - 1 ≤ i.val) : ψOf u (eu (S.tauOf u o i)) = 0 := by
  obtain ⟨⟨p, y, hy⟩, rfl⟩ := S.axis_out i hi
  rw [tauOf_out]
  show ∑ q, eu (⟨p, u p + y⟩ : S.Sym) ⟨q, u q⟩ = 0
  exact sum_eq_zero fun q _ => by simp [eu, S.out_ne u y hy]

def srcPick (i : Fin S.auxDim) : Prop :=
  S.L - 1 ≤ i.val ∧ R.blue (S.tauOf R.v (fun _ => S.p₀) i)

def dstPick (i : Fin S.auxDim) : Prop :=
  S.L - 1 ≤ i.val ∧ ¬ R.blue (S.tauOf R.w (fun _ => S.p₀) i)

instance : DecidablePred R.srcPick := fun _ => Classical.dec _
instance : DecidablePred R.dstPick := fun _ => Classical.dec _

def srcHalf (isDual : Bool) (ps : Fin S.L) (O : S.Order ps) : Half S.Sym S.auxDim :=
  S.mkHalf hL R.v isDual LinearMap.id Function.injective_id (ψOf R.v) (fun _ hy => hy) ps O
    (ψOf_eu_mk R.v ps) R.srcPick (fun i hi => ψOf_pick R.v O.pos i hi.1)

def dstHalf (isDual : Bool) (ps : Fin S.L) (O : S.Order ps) : Half S.Sym S.auxDim :=
  S.mkHalf hL R.w isDual LinearMap.id Function.injective_id (ψOf R.w) (fun _ hy => hy) ps O
    (ψOf_eu_mk R.w ps) R.dstPick (fun i hi => ψOf_pick R.w O.pos i hi.1)

variable (isDual : Bool) (ps : Fin S.L) (O : S.Order ps)

theorem src_inT (s : S.Sym) : (R.srcHalf hL isDual ps O).inT s ↔ R.blue s := by
  show (∃ i, R.srcPick i ∧ S.tauOf R.v O.pos i = s) ↔ R.blue s
  constructor
  · rintro ⟨i, ⟨hi, hb⟩, rfl⟩
    rwa [S.tauOf_out' R.v (fun _ => S.p₀) O.pos i hi] at hb
  · intro hb
    obtain ⟨p, l⟩ := s
    have hl : l ≠ R.v p := by
      intro hl; subst hl; exact R.srcRed p hb
    have hy : l + R.v p ≠ 0 := fun h => hl (eq_of_add_eq_zero' S h)
    refine ⟨S.auxIndex (.inl ⟨p, ⟨l + R.v p, hy⟩⟩), ⟨S.out_ge _, ?_⟩, ?_⟩
    · rw [tauOf_out]; simp only [S.char2]; exact hb
    · rw [tauOf_out]; simp only [S.char2]

theorem dst_inT (s : S.Sym) : (R.dstHalf hL isDual ps O).inT s ↔ ¬ R.blue s := by
  show (∃ i, R.dstPick i ∧ S.tauOf R.w O.pos i = s) ↔ ¬ R.blue s
  constructor
  · rintro ⟨i, ⟨hi, hb⟩, rfl⟩
    rwa [S.tauOf_out' R.w (fun _ => S.p₀) O.pos i hi] at hb
  · intro hnb
    obtain ⟨p, l⟩ := s
    have hl : l ≠ R.w p := by
      intro hl; subst hl; exact hnb (R.dstBlue p)
    have hy : l + R.w p ≠ 0 := fun h => hl (eq_of_add_eq_zero' S h)
    refine ⟨S.auxIndex (.inl ⟨p, ⟨l + R.w p, hy⟩⟩), ⟨S.out_ge _, ?_⟩, ?_⟩
    · rw [tauOf_out]; simp only [S.char2]; exact hnb
    · rw [tauOf_out]; simp only [S.char2]

theorem src_e_out (x : Space (Fin S.auxDim)) (i : Fin S.auxDim) (hi : S.L - 1 ≤ i.val) :
    (R.srcHalf hL isDual ps O).e x i = x i := by
  obtain ⟨⟨p, y, hy⟩, rfl⟩ := S.axis_out i hi
  show S.frm hL R.v isDual (Sum.elim 0 x) (S.tauOf R.v O.pos (S.auxIndex (.inl ⟨p, ⟨y, hy⟩⟩))) = _
  rw [tauOf_out, S.frm_at_out hL R.v isDual x y hy]

theorem dst_e_out (x : Space (Fin S.auxDim)) (i : Fin S.auxDim) (hi : S.L - 1 ≤ i.val) :
    (R.dstHalf hL isDual ps O).e x i = x i := by
  obtain ⟨⟨p, y, hy⟩, rfl⟩ := S.axis_out i hi
  show S.frm hL R.w isDual (Sum.elim 0 x) (S.tauOf R.w O.pos (S.auxIndex (.inl ⟨p, ⟨y, hy⟩⟩))) = _
  rw [tauOf_out, S.frm_at_out hL R.w isDual x y hy]

theorem src_e_inside (x x' : Space (Fin S.auxDim))
    (hx : ∀ i : Fin S.auxDim, i.val < S.L - 1 → x i = x' i) (i : Fin S.auxDim) (hi : i.val < S.L - 1) :
    (R.srcHalf hL isDual ps O).e x i = (R.srcHalf hL isDual ps O).e x' i := by
  show S.frm hL R.v isDual (Sum.elim 0 x) (S.tauOf R.v O.pos i) =
    S.frm hL R.v isDual (Sum.elim 0 x') (S.tauOf R.v O.pos i)
  rw [S.tauOf_lt R.v O.pos i hi]
  exact S.frm_inside hL R.v isDual x x' hx _ rfl

theorem dst_e_inside (x x' : Space (Fin S.auxDim))
    (hx : ∀ i : Fin S.auxDim, i.val < S.L - 1 → x i = x' i) (i : Fin S.auxDim) (hi : i.val < S.L - 1) :
    (R.dstHalf hL isDual ps O).e x i = (R.dstHalf hL isDual ps O).e x' i := by
  show S.frm hL R.w isDual (Sum.elim 0 x) (S.tauOf R.w O.pos i) =
    S.frm hL R.w isDual (Sum.elim 0 x') (S.tauOf R.w O.pos i)
  rw [S.tauOf_lt R.w O.pos i hi]
  exact S.frm_inside hL R.w isDual x x' hx _ rfl

end PlainRect

end
end Multiscale.Shape


