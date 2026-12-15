-- Prove2me | Definitions.hex_3d.hex_6e.Def_NCTSof09
-- name    : NCTSof09
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:16:12.551514+00:00
-- url     : https://prove2.me/theorems/3d6ebee4-b3b2-5f97-9189-cecb625d4925
-- title:
--   Computable game witnesses and machine data
-- statement:
--   The finite witness relation is expressed with primitive recursive operations on raw encodings. This gives a search procedure for strict game thresholds. Machine configurations carry explicit data needed to bound the cost of simulation.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Cost/MachineData.lean
--   Companion modules in the same revision include MIPRE.Foundations.ValueApprox.RawPrimrec, MIPRE.Foundations.ValueApprox.RE, MIPRE.Foundations.Cost.Toolkit, MIPRE.Foundations.Cost.Machine.

import Mathlib.Computability.RE
import Mathlib.Logic.Function.Iterate
import Definitions.hex_57.hex_8c.Def_NCTSof08
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_ee.hex_fe.Def_NCTSof04
import Definitions.hex_13.hex_38.Def_NCTSof03

/- MIPRE.Foundations.ValueApprox.RawPrimrec -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The certificate check is primitive recursive

`MIPRE.ValueApprox.primrecPred_check`: `Check g p q r` is a primitive recursive predicate of
`(g, p, q, r)`. The proof follows the definitions in `MIPRE.Foundations.ValueApprox.RawStrategy`
one by one, with Mathlib's combinators for lists (`Primrec.list_map`, `list_getD`, `list_range`,
the bounded quantifiers `PrimrecRel.forall_lt`, `exists_lt`, `exists_mem_list`) and the arithmetic
of `MIPRE.Foundations.ValueApprox.RawInt`.
-/

namespace HaltingGameValue.GameData

theorem primrec_equivTuple : Primrec equivTuple := Primrec.of_equiv
theorem primrec_nX : Primrec nX := Primrec.fst.comp primrec_equivTuple
theorem primrec_nA : Primrec nA := (Primrec.fst.comp Primrec.snd).comp primrec_equivTuple
theorem primrec_w : Primrec w :=
  (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp primrec_equivTuple
theorem primrec_acc : Primrec acc :=
  (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).comp primrec_equivTuple

end HaltingGameValue.GameData

namespace MIPRE.ValueApprox

open HaltingGameValue (GameData)
open Primrec

/-! ## Generic combinators -/

theorem primrec_natSum : Primrec (List.sum : List ℕ → ℕ) :=
  (list_foldr Primrec.id (const 0)
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq fun l => by
      simp [List.sum_eq_foldr]

theorem primrecPred_forall_lt {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Prop}
    (hn : Primrec n) (hp : PrimrecRel p) : PrimrecPred fun a => ∀ i < n a, p a i := by
  have h1 : PrimrecRel fun (i : ℕ) (a : α) => p a i := hp.swap
  have h2 := (PrimrecRel.forall_mem_list h1).comp (list_range.comp hn) Primrec.id
  exact h2.of_eq fun a => by simp [List.mem_range]

theorem primrecPred_exists_lt {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Prop}
    (hn : Primrec n) (hp : PrimrecRel p) : PrimrecPred fun a => ∃ i < n a, p a i := by
  have h1 : PrimrecRel fun (i : ℕ) (a : α) => p a i := hp.swap
  have h2 := (PrimrecRel.exists_mem_list h1).comp (list_range.comp hn) Primrec.id
  exact h2.of_eq fun a => by simp [List.mem_range]

theorem primrec_gsum {α : Type*} [Primcodable α] {n : α → ℕ} {f : α → ℕ → GInt} (hn : Primrec n)
    (hf : Primrec₂ f) : Primrec fun a => gsum (n a) (f a) :=
  GInt.primrec_sum.comp (list_map (list_range.comp hn) hf)

theorem primrec_psum {α : Type*} [Primcodable α] {n : α → ℕ} {f : α → ℕ → PInt} (hn : Primrec n)
    (hf : Primrec₂ f) : Primrec fun a => psum (n a) (f a) :=
  PInt.primrec_sum.comp (list_map (list_range.comp hn) hf)

theorem primrec_entry : Primrec fun p : GMat × ℕ × ℕ => entry p.1 p.2.1 p.2.2 :=
  (list_getD GInt.zero).comp ((list_getD []).comp fst (fst.comp snd)) (snd.comp snd)

theorem primrec_vget : Primrec fun p : List GInt × ℕ => vget p.1 p.2 :=
  (list_getD GInt.zero).comp fst snd

/-! ## The measurement checks -/

theorem primrecPred_isHermRaw : PrimrecPred fun p : GMat × ℕ => IsHermRaw p.1 p.2 := by
  -- body, as a relation in `j` and `((M, d), i)`
  have hbody : PrimrecRel fun (x : (GMat × ℕ) × ℕ) (j : ℕ) =>
      GInt.Eq' (entry x.1.1 x.2 j) (GInt.conj (entry x.1.1 j x.2)) :=
    GInt.primrecRel_eq'.comp
      (primrec_entry.comp ((fst.comp fst).comp fst |>.pair ((snd.comp fst).pair snd)))
      (GInt.primrec_conj.comp
        (primrec_entry.comp ((fst.comp fst).comp fst |>.pair (snd.pair (snd.comp fst)))))
  have hinner : PrimrecRel fun (p : GMat × ℕ) (i : ℕ) =>
      ∀ j < p.2, GInt.Eq' (entry p.1 i j) (GInt.conj (entry p.1 j i)) :=
    primrecPred_forall_lt (snd.comp fst) hbody
  exact primrecPred_forall_lt snd hinner

theorem primrecPred_isIdemRaw : PrimrecPred fun p : GMat × ℕ × ℕ => IsIdemRaw p.1 p.2.1 p.2.2 := by
  -- the sum `∑_{l < d} M i l * M l j`, as a function of `(((M, d, k), i), j)`
  have hsum : Primrec fun x : ((GMat × ℕ × ℕ) × ℕ) × ℕ =>
      gsum x.1.1.2.1 fun l => GInt.mul (entry x.1.1.1 x.1.2 l) (entry x.1.1.1 l x.2) :=
    primrec_gsum ((fst.comp snd).comp (fst.comp fst))
      (GInt.primrec_mul.comp
        (primrec_entry.comp
          (((fst.comp fst).comp (fst.comp fst)).pair ((snd.comp (fst.comp fst)).pair snd)))
        (primrec_entry.comp
          (((fst.comp fst).comp (fst.comp fst)).pair (snd.pair (snd.comp fst))))).to₂
  have hbody : PrimrecRel fun (x : (GMat × ℕ × ℕ) × ℕ) (j : ℕ) =>
      GInt.Eq' (gsum x.1.2.1 fun l => GInt.mul (entry x.1.1 x.2 l) (entry x.1.1 l j))
        (GInt.mul (GInt.ofNat x.1.2.2) (entry x.1.1 x.2 j)) :=
    GInt.primrecRel_eq'.comp hsum
      (GInt.primrec_mul.comp (GInt.primrec_ofNat.comp ((snd.comp snd).comp (fst.comp fst)))
        (primrec_entry.comp (((fst.comp fst).comp fst).pair ((snd.comp fst).pair snd))))
  have hinner : PrimrecRel fun (p : GMat × ℕ × ℕ) (i : ℕ) =>
      ∀ j < p.2.1, GInt.Eq' (gsum p.2.1 fun l => GInt.mul (entry p.1 i l) (entry p.1 l j))
        (GInt.mul (GInt.ofNat p.2.2) (entry p.1 i j)) :=
    primrecPred_forall_lt ((fst.comp snd).comp fst) hbody
  exact primrecPred_forall_lt (fst.comp snd) hinner

theorem primrecPred_isSumRaw :
    PrimrecPred fun p : List GMat × ℕ × ℕ × ℕ => IsSumRaw p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  -- `∑_{a ≤ nA} entry (Ms a) i j` as a function of `(((Ms, nA, d, k), i), j)`
  have hsum : Primrec fun x : ((List GMat × ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      gsum (x.1.1.2.1 + 1) fun a => entry (x.1.1.1.getD a []) x.1.2 x.2 :=
    primrec_gsum (succ.comp ((fst.comp snd).comp (fst.comp fst)))
      (primrec_entry.comp
        (((list_getD []).comp ((fst.comp (fst.comp fst)).comp fst) snd).pair
          ((snd.comp (fst.comp fst)).pair (snd.comp fst)))).to₂
  have hbody : PrimrecRel fun (x : (List GMat × ℕ × ℕ × ℕ) × ℕ) (j : ℕ) =>
      GInt.Eq' (gsum (x.1.2.1 + 1) fun a => entry (x.1.1.getD a []) x.2 j)
        (if x.2 = j then GInt.ofNat x.1.2.2.2 else GInt.zero) :=
    GInt.primrecRel_eq'.comp hsum
      (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd)
        (GInt.primrec_ofNat.comp ((snd.comp (snd.comp snd)).comp (fst.comp fst)))
        (const GInt.zero))
  have hinner : PrimrecRel fun (p : List GMat × ℕ × ℕ × ℕ) (i : ℕ) =>
      ∀ j < p.2.2.1, GInt.Eq' (gsum (p.2.1 + 1) fun a => entry (p.1.getD a []) i j)
        (if i = j then GInt.ofNat p.2.2.2 else GInt.zero) :=
    primrecPred_forall_lt ((fst.comp (snd.comp snd)).comp fst) hbody
  exact primrecPred_forall_lt (fst.comp (snd.comp snd)) hinner

theorem primrecPred_isPVMRaw :
    PrimrecPred fun p : List GMat × ℕ × ℕ × ℕ => IsPVMRaw p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hbody : PrimrecRel fun (p : List GMat × ℕ × ℕ × ℕ) (a : ℕ) =>
      IsHermRaw (p.1.getD a []) p.2.2.1 ∧ IsIdemRaw (p.1.getD a []) p.2.2.1 p.2.2.2 :=
    PrimrecPred.and
      (primrecPred_isHermRaw.comp
        (((list_getD []).comp (fst.comp fst) snd).pair ((fst.comp (snd.comp snd)).comp fst)))
      (primrecPred_isIdemRaw.comp
        (((list_getD []).comp (fst.comp fst) snd).pair
          (((fst.comp (snd.comp snd)).comp fst).pair ((snd.comp (snd.comp snd)).comp fst))))
  exact PrimrecPred.and (primrecPred_forall_lt (succ.comp (fst.comp snd)) hbody)
    primrecPred_isSumRaw

/-! ## The value

The compositions below are split into one lemma per level of summation, and intermediate facts
are stated without type ascriptions where their type is determined: elaborating a deep
composition against a large expected type is what exhausts the heartbeat budget, not the
mathematics. -/

/-- The context of the Born numerator: the two matrices, the two dimensions, the state. -/
abbrev QuadCtx := (GMat × GMat) × (ℕ × ℕ) × List GInt

/-- The innermost term of `quadRaw`, at `((((q, i), j), k), l)`. -/
theorem primrec_quadRawBody : Primrec fun x : (((QuadCtx × ℕ) × ℕ) × ℕ) × ℕ =>
    GInt.mul (GInt.mul (GInt.conj (vget x.1.1.1.1.2.2 (x.1.1.1.2 * x.1.1.1.1.2.1.2 + x.1.1.2)))
      (GInt.mul (entry x.1.1.1.1.1.1 x.1.1.1.2 x.1.2) (entry x.1.1.1.1.1.2 x.1.1.2 x.2)))
      (vget x.1.1.1.1.2.2 (x.1.2 * x.1.1.1.1.2.1.2 + x.2)) := by
  have hq4 : Primrec fun x : (((QuadCtx × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1 :=
    fst.comp (fst.comp (fst.comp fst))
  have hi4 : Primrec fun x : (((QuadCtx × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2 :=
    snd.comp (fst.comp (fst.comp fst))
  have hj4 : Primrec fun x : (((QuadCtx × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2 := snd.comp (fst.comp fst)
  have hk4 : Primrec fun x : (((QuadCtx × ℕ) × ℕ) × ℕ) × ℕ => x.1.2 := snd.comp fst
  have hl4 : Primrec fun x : (((QuadCtx × ℕ) × ℕ) × ℕ) × ℕ => x.2 := snd
  have hdB4 := (snd.comp (fst.comp snd)).comp hq4
  have hvv4 := (snd.comp snd).comp hq4
  have hA4 := primrec_entry.comp (((fst.comp fst).comp hq4).pair (hi4.pair hk4))
  have hB4 := primrec_entry.comp (((snd.comp fst).comp hq4).pair (hj4.pair hl4))
  have hidx1 := nat_add.comp (nat_mul.comp hi4 hdB4) hj4
  have hidx2 := nat_add.comp (nat_mul.comp hk4 hdB4) hl4
  have hv1 := primrec_vget.comp (hvv4.pair hidx1)
  have hv2 := primrec_vget.comp (hvv4.pair hidx2)
  have hAB := GInt.primrec_mul.comp hA4 hB4
  have hc1 := GInt.primrec_conj.comp hv1
  have hcAB := GInt.primrec_mul.comp hc1 hAB
  have hfin := GInt.primrec_mul.comp hcAB hv2
  exact hfin

theorem primrec_quadRaw :
    Primrec fun q : QuadCtx => quadRaw q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2 := by
  have h3 : Primrec fun x : ((QuadCtx × ℕ) × ℕ) × ℕ =>
      gsum x.1.1.1.2.1.2 fun l =>
        GInt.mul (GInt.mul (GInt.conj (vget x.1.1.1.2.2 (x.1.1.2 * x.1.1.1.2.1.2 + x.1.2)))
          (GInt.mul (entry x.1.1.1.1.1 x.1.1.2 x.2) (entry x.1.1.1.1.2 x.1.2 l)))
          (vget x.1.1.1.2.2 (x.2 * x.1.1.1.2.1.2 + l)) :=
    primrec_gsum ((snd.comp (fst.comp snd)).comp (fst.comp (fst.comp fst)))
      primrec_quadRawBody.to₂
  have h2 : Primrec fun x : (QuadCtx × ℕ) × ℕ =>
      gsum x.1.1.2.1.1 fun k => gsum x.1.1.2.1.2 fun l =>
        GInt.mul (GInt.mul (GInt.conj (vget x.1.1.2.2 (x.1.2 * x.1.1.2.1.2 + x.2)))
          (GInt.mul (entry x.1.1.1.1 x.1.2 k) (entry x.1.1.1.2 x.2 l)))
          (vget x.1.1.2.2 (k * x.1.1.2.1.2 + l)) :=
    primrec_gsum ((fst.comp (fst.comp snd)).comp (fst.comp fst)) h3.to₂
  have h1 : Primrec fun x : QuadCtx × ℕ =>
      gsum x.1.2.1.2 fun j => gsum x.1.2.1.1 fun k => gsum x.1.2.1.2 fun l =>
        GInt.mul (GInt.mul (GInt.conj (vget x.1.2.2 (x.2 * x.1.2.1.2 + j)))
          (GInt.mul (entry x.1.1.1 x.2 k) (entry x.1.1.2 j l)))
          (vget x.1.2.2 (k * x.1.2.1.2 + l)) :=
    primrec_gsum ((snd.comp (fst.comp snd)).comp fst) h2.to₂
  have h0 : Primrec fun q : QuadCtx =>
      gsum q.2.1.1 fun i => gsum q.2.1.2 fun j => gsum q.2.1.1 fun k => gsum q.2.1.2 fun l =>
        GInt.mul (GInt.mul (GInt.conj (vget q.2.2 (i * q.2.1.2 + j)))
          (GInt.mul (entry q.1.1 i k) (entry q.1.2 j l)))
          (vget q.2.2 (k * q.2.1.2 + l)) :=
    primrec_gsum (fst.comp (fst.comp snd)) h1.to₂
  exact h0.of_eq fun q => rfl

theorem primrec_normRaw : Primrec fun p : List GInt × ℕ × ℕ => normRaw p.1 p.2.1 p.2.2 := by
  -- level 2: `x = ((v, dA, dB), i), j)`
  have hidx : Primrec fun x : ((List GInt × ℕ × ℕ) × ℕ) × ℕ => x.1.2 * x.1.1.2.2 + x.2 :=
    nat_add.comp (nat_mul.comp (snd.comp fst) ((snd.comp snd).comp (fst.comp fst))) snd
  have hv : Primrec fun x : ((List GInt × ℕ × ℕ) × ℕ) × ℕ =>
      vget x.1.1.1 (x.1.2 * x.1.1.2.2 + x.2) :=
    primrec_vget.comp ((fst.comp (fst.comp fst)).pair hidx)
  have hmul : Primrec fun x : ((List GInt × ℕ × ℕ) × ℕ) × ℕ =>
      GInt.mul (GInt.conj (vget x.1.1.1 (x.1.2 * x.1.1.2.2 + x.2)))
        (vget x.1.1.1 (x.1.2 * x.1.1.2.2 + x.2)) :=
    GInt.primrec_mul.comp (GInt.primrec_conj.comp hv) hv
  have hbody : Primrec fun x : ((List GInt × ℕ × ℕ) × ℕ) × ℕ =>
      (GInt.mul (GInt.conj (vget x.1.1.1 (x.1.2 * x.1.1.2.2 + x.2)))
        (vget x.1.1.1 (x.1.2 * x.1.1.2.2 + x.2))).1 :=
    fst.comp hmul
  have h1 : Primrec fun y : (List GInt × ℕ × ℕ) × ℕ => psum y.1.2.2 fun j =>
      (GInt.mul (GInt.conj (vget y.1.1 (y.2 * y.1.2.2 + j)))
        (vget y.1.1 (y.2 * y.1.2.2 + j))).1 :=
    primrec_psum ((snd.comp snd).comp fst) hbody.to₂
  have h2 : Primrec fun p : List GInt × ℕ × ℕ => psum p.2.1 fun i => psum p.2.2 fun j =>
      (GInt.mul (GInt.conj (vget p.1 (i * p.2.2 + j))) (vget p.1 (i * p.2.2 + j))).1 :=
    primrec_psum (fst.comp snd) h1.to₂
  exact h2.of_eq fun p => rfl

theorem primrec_questionWeight :
    Primrec fun p : GameData × ℕ × ℕ => p.1.questionWeight p.2.1 p.2.2 := by
  have hR : PrimrecRel fun (t : ℕ × ℕ × ℕ) (b : ℕ × ℕ) => t.1 = b.1 ∧ t.2.1 = b.2 :=
    PrimrecPred.and (Primrec.eq.comp (fst.comp fst) (fst.comp snd))
      (Primrec.eq.comp ((fst.comp snd).comp fst) (snd.comp snd))
  have hfilter : Primrec fun p : GameData × ℕ × ℕ =>
      p.1.w.filter fun t => decide (t.1 = p.2.1 ∧ t.2.1 = p.2.2) :=
    (PrimrecRel.listFilter hR).comp (GameData.primrec_w.comp fst) snd
  have hmap : Primrec fun p : GameData × ℕ × ℕ =>
      (p.1.w.filter fun t => decide (t.1 = p.2.1 ∧ t.2.1 = p.2.2)).map fun t => t.2.2 :=
    list_map hfilter ((snd.comp snd).comp snd)
  have hsum := primrec_natSum.comp hmap
  exact hsum.of_eq fun p => rfl

theorem sum_range_eq_list_sum (n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]
    simp

theorem totalWeight_eq (g : GameData) :
    g.totalWeight = ((List.range (g.nX + 1)).map fun x =>
      ((List.range (g.nX + 1)).map fun y => g.questionWeight x y).sum).sum := by
  unfold GameData.totalWeight
  rw [Fin.sum_univ_eq_sum_range (fun x => ∑ y : Fin (g.nX + 1), g.questionWeight x y.val),
    sum_range_eq_list_sum]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun y => g.questionWeight x y), sum_range_eq_list_sum]

theorem primrec_questionWeight' :
    Primrec fun z : (GameData × ℕ) × ℕ => z.1.1.questionWeight z.1.2 z.2 := by
  have hargs : Primrec fun z : (GameData × ℕ) × ℕ => (z.1.1, z.1.2, z.2) :=
    (fst.comp fst).pair ((snd.comp fst).pair snd)
  have hqw := primrec_questionWeight.comp hargs
  exact hqw.of_eq fun z => rfl

theorem primrec_totalWeightInner : Primrec fun z : GameData × ℕ =>
    ((List.range (z.1.nX + 1)).map fun y => z.1.questionWeight z.2 y).sum := by
  have hmap := list_map (list_range.comp (succ.comp (GameData.primrec_nX.comp fst)))
    primrec_questionWeight'.to₂
  have hsum := primrec_natSum.comp hmap
  exact hsum.of_eq fun z => rfl

theorem primrec_totalWeight : Primrec GameData.totalWeight := by
  have hmap := list_map (list_range.comp (succ.comp GameData.primrec_nX))
    primrec_totalWeightInner.to₂
  have hsum := primrec_natSum.comp hmap
  exact hsum.of_eq fun g => (totalWeight_eq g).symm

theorem primrec_wt : Primrec fun p : GameData × ℕ × ℕ => wt p.1 p.2.1 p.2.2 := by
  have hzero : PrimrecPred fun p : GameData × ℕ × ℕ => p.1.totalWeight = 0 :=
    Primrec.eq.comp (primrec_totalWeight.comp fst) (const 0)
  have hpt : Primrec fun p : GameData × ℕ × ℕ => if p.2.1 = 0 ∧ p.2.2 = 0 then 1 else 0 :=
    Primrec.ite (PrimrecPred.and (Primrec.eq.comp (fst.comp snd) (const 0))
      (Primrec.eq.comp (snd.comp snd) (const 0))) (const 1) (const 0)
  have h : Primrec fun p : GameData × ℕ × ℕ =>
      if p.1.totalWeight = 0 then (if p.2.1 = 0 ∧ p.2.2 = 0 then 1 else 0)
      else p.1.questionWeight p.2.1 p.2.2 :=
    Primrec.ite hzero hpt primrec_questionWeight
  exact h.of_eq fun p => rfl

theorem primrec_W : Primrec W := by
  have h : Primrec fun g : GameData => if g.totalWeight = 0 then 1 else g.totalWeight :=
    Primrec.ite (Primrec.eq.comp primrec_totalWeight (const 0)) (const 1) primrec_totalWeight
  exact h.of_eq fun g => rfl

theorem primrec_Draw :
    Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ => Draw p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have htuple : Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ =>
      (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) := snd
  have hmem : PrimrecPred fun p : GameData × ℕ × ℕ × ℕ × ℕ =>
      (p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) ∈ p.1.acc := by
    have := (PrimrecRel.exists_mem_list (R := fun (t u : ℕ × ℕ × ℕ × ℕ) => t = u)
      Primrec.eq).comp (GameData.primrec_acc.comp fst) htuple
    exact this.of_eq fun p => by simp
  have hcond : PrimrecPred fun p : GameData × ℕ × ℕ × ℕ × ℕ =>
      p.2.1 = p.2.2.1 ∧ p.2.2.2.1 ≠ p.2.2.2.2 :=
    PrimrecPred.and (Primrec.eq.comp (fst.comp snd) (fst.comp (snd.comp snd)))
      (PrimrecPred.not (Primrec.eq.comp (fst.comp (snd.comp (snd.comp snd)))
        (snd.comp (snd.comp (snd.comp snd)))))
  have h : Primrec fun p : GameData × ℕ × ℕ × ℕ × ℕ =>
      if p.2.1 = p.2.2.1 ∧ p.2.2.2.1 ≠ p.2.2.2.2 then false
      else decide ((p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2) ∈ p.1.acc) :=
    Primrec.ite hcond (const false) (primrecPred_iff_primrec_decide.mp hmem)
  exact h.of_eq fun p => rfl

theorem primrec_matA : Primrec fun p : RawStrategy × ℕ × ℕ => p.1.matA p.2.1 p.2.2 :=
  (list_getD []).comp ((list_getD []).comp (RawStrategy.primrec_QA.comp fst) (fst.comp snd))
    (snd.comp snd)

theorem primrec_matB : Primrec fun p : RawStrategy × ℕ × ℕ => p.1.matB p.2.1 p.2.2 :=
  (list_getD []).comp ((list_getD []).comp (RawStrategy.primrec_QB.comp fst) (fst.comp snd))
    (snd.comp snd)

/-- The contexts of the numerator, from the innermost level `((((g, r), x), y), a), b)` out. -/
abbrev NumCtx4 := ((((GameData × RawStrategy) × ℕ) × ℕ) × ℕ) × ℕ
abbrev NumCtx3 := (((GameData × RawStrategy) × ℕ) × ℕ) × ℕ
abbrev NumCtx2 := ((GameData × RawStrategy) × ℕ) × ℕ
abbrev NumCtx1 := (GameData × RawStrategy) × ℕ

/-- The innermost term of `numer`. -/
theorem primrec_numerBody : Primrec fun x : NumCtx4 =>
    if Draw x.1.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2 = true then
      (quadRaw (x.1.1.1.1.2.matA x.1.1.1.2 x.1.2) (x.1.1.1.1.2.matB x.1.1.2 x.2)
        x.1.1.1.1.2.dA x.1.1.1.1.2.dB x.1.1.1.1.2.v).1
    else PInt.zero := by
  have hg4 : Primrec fun x : NumCtx4 => x.1.1.1.1.1 := fst.comp (fst.comp (fst.comp (fst.comp fst)))
  have hr4 : Primrec fun x : NumCtx4 => x.1.1.1.1.2 := snd.comp (fst.comp (fst.comp (fst.comp fst)))
  have hx4 : Primrec fun x : NumCtx4 => x.1.1.1.2 := snd.comp (fst.comp (fst.comp fst))
  have hy4 : Primrec fun x : NumCtx4 => x.1.1.2 := snd.comp (fst.comp fst)
  have ha4 : Primrec fun x : NumCtx4 => x.1.2 := snd.comp fst
  have hb4 : Primrec fun x : NumCtx4 => x.2 := snd
  have hmA := primrec_matA.comp (hr4.pair (hx4.pair ha4))
  have hmB := primrec_matB.comp (hr4.pair (hy4.pair hb4))
  have hdA := RawStrategy.primrec_dA.comp hr4
  have hdB := RawStrategy.primrec_dB.comp hr4
  have hvv := RawStrategy.primrec_v.comp hr4
  have hctx := (hmA.pair hmB).pair ((hdA.pair hdB).pair hvv)
  have hquad := primrec_quadRaw.comp hctx
  have hq1 := fst.comp hquad
  have hD := primrec_Draw.comp (hg4.pair (hx4.pair (hy4.pair (ha4.pair hb4))))
  have hDp := Primrec.eq.comp hD (const true)
  exact Primrec.ite hDp hq1 (const PInt.zero)

theorem primrec_numer3 : Primrec fun x : NumCtx3 =>
    psum (x.1.1.1.1.nA + 1) fun b =>
      if Draw x.1.1.1.1 x.1.1.2 x.1.2 x.2 b = true then
        (quadRaw (x.1.1.1.2.matA x.1.1.2 x.2) (x.1.1.1.2.matB x.1.2 b)
          x.1.1.1.2.dA x.1.1.1.2.dB x.1.1.1.2.v).1
      else PInt.zero :=
  primrec_psum (succ.comp (GameData.primrec_nA.comp (fst.comp (fst.comp (fst.comp fst)))))
    primrec_numerBody.to₂

theorem primrec_numer2sum : Primrec fun x : NumCtx2 =>
    psum (x.1.1.1.nA + 1) fun a => psum (x.1.1.1.nA + 1) fun b =>
      if Draw x.1.1.1 x.1.2 x.2 a b = true then
        (quadRaw (x.1.1.2.matA x.1.2 a) (x.1.1.2.matB x.2 b)
          x.1.1.2.dA x.1.1.2.dB x.1.1.2.v).1
      else PInt.zero :=
  primrec_psum (succ.comp (GameData.primrec_nA.comp (fst.comp (fst.comp fst))))
    primrec_numer3.to₂

theorem primrec_numer2wt : Primrec fun x : NumCtx2 => PInt.ofNat (wt x.1.1.1 x.1.2 x.2) := by
  have hargs : Primrec fun x : NumCtx2 => (x.1.1.1, x.1.2, x.2) :=
    (fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)
  have h := PInt.primrec_ofNat.comp (primrec_wt.comp hargs)
  exact h.of_eq fun x => rfl

theorem primrec_numer2 : Primrec fun x : NumCtx2 =>
    PInt.mul (PInt.ofNat (wt x.1.1.1 x.1.2 x.2)) (psum (x.1.1.1.nA + 1) fun a =>
      psum (x.1.1.1.nA + 1) fun b =>
        if Draw x.1.1.1 x.1.2 x.2 a b = true then
          (quadRaw (x.1.1.2.matA x.1.2 a) (x.1.1.2.matB x.2 b)
            x.1.1.2.dA x.1.1.2.dB x.1.1.2.v).1
        else PInt.zero) :=
  PInt.primrec_mul.comp primrec_numer2wt primrec_numer2sum

theorem primrec_numer1 : Primrec fun x : NumCtx1 =>
    psum (x.1.1.nX + 1) fun y =>
      PInt.mul (PInt.ofNat (wt x.1.1 x.2 y)) (psum (x.1.1.nA + 1) fun a =>
        psum (x.1.1.nA + 1) fun b =>
          if Draw x.1.1 x.2 y a b = true then
            (quadRaw (x.1.2.matA x.2 a) (x.1.2.matB y b) x.1.2.dA x.1.2.dB x.1.2.v).1
          else PInt.zero) :=
  primrec_psum (succ.comp (GameData.primrec_nX.comp (fst.comp fst))) primrec_numer2.to₂

theorem primrec_numer : Primrec fun p : GameData × RawStrategy => numer p.1 p.2 := by
  have h0 : Primrec fun p : GameData × RawStrategy =>
      psum (p.1.nX + 1) fun x => psum (p.1.nX + 1) fun y =>
        PInt.mul (PInt.ofNat (wt p.1 x y)) (psum (p.1.nA + 1) fun a =>
          psum (p.1.nA + 1) fun b =>
            if Draw p.1 x y a b = true then
              (quadRaw (p.2.matA x a) (p.2.matB y b) p.2.dA p.2.dB p.2.v).1
            else PInt.zero) :=
    primrec_psum (succ.comp (GameData.primrec_nX.comp fst)) primrec_numer1.to₂
  exact h0.of_eq fun p => rfl

/-- The context of the check: `((g, p, q), r)`. -/
abbrev CheckCtx := (GameData × ℕ × ℕ) × RawStrategy

theorem primrecPred_valueTest :
    PrimrecPred fun p : CheckCtx => ValueTest p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hg : Primrec fun p : CheckCtx => p.1.1 := fst.comp fst
  have hr : Primrec fun p : CheckCtx => p.2 := snd
  have hnum := primrec_numer.comp (hg.pair hr)
  have hq : Primrec fun p : CheckCtx => p.1.2.2 := (snd.comp snd).comp fst
  have hp : Primrec fun p : CheckCtx => p.1.2.1 := (fst.comp snd).comp fst
  have hk := RawStrategy.primrec_k.comp hr
  have hq0 := Primrec.eq.comp hq (const 0)
  have hL := PrimrecPred.and hq0 (PInt.primrecRel_lt'.comp (const PInt.zero) hnum)
  have hcoef := nat_mul.comp (nat_mul.comp hp (primrec_W.comp hg)) (nat_mul.comp hk hk)
  have hnorm := primrec_normRaw.comp ((RawStrategy.primrec_v.comp hr).pair
      ((RawStrategy.primrec_dA.comp hr).pair (RawStrategy.primrec_dB.comp hr)))
  have hlhs := PInt.primrec_mul.comp (PInt.primrec_ofNat.comp hcoef) hnorm
  have hrhs := PInt.primrec_mul.comp (PInt.primrec_ofNat.comp hq) hnum
  have hR := PrimrecPred.and (PrimrecPred.not hq0) (PInt.primrecRel_lt'.comp hlhs hrhs)
  have h := PrimrecPred.or hL hR
  exact h.of_eq fun p => Iff.rfl

theorem primrecPred_checkA : PrimrecPred fun p : CheckCtx =>
    ∀ x < p.1.1.nX + 1, IsPVMRaw (p.2.QA.getD x []) p.1.1.nA p.2.dA p.2.k := by
  have hg : Primrec fun p : CheckCtx => p.1.1 := fst.comp fst
  have hr : Primrec fun p : CheckCtx => p.2 := snd
  have hnX : Primrec fun p : CheckCtx => p.1.1.nX + 1 := succ.comp (GameData.primrec_nX.comp hg)
  have hargs : Primrec fun z : CheckCtx × ℕ =>
      (z.1.2.QA.getD z.2 [], z.1.1.1.nA, z.1.2.dA, z.1.2.k) :=
    ((list_getD []).comp (RawStrategy.primrec_QA.comp (hr.comp fst)) snd).pair
      ((GameData.primrec_nA.comp (hg.comp fst)).pair
        ((RawStrategy.primrec_dA.comp (hr.comp fst)).pair (RawStrategy.primrec_k.comp (hr.comp fst))))
  have hbody : PrimrecRel fun (z : CheckCtx) (x : ℕ) =>
      IsPVMRaw (z.2.QA.getD x []) z.1.1.nA z.2.dA z.2.k :=
    primrecPred_isPVMRaw.comp hargs
  exact primrecPred_forall_lt hnX hbody

theorem primrecPred_checkB : PrimrecPred fun p : CheckCtx =>
    ∀ y < p.1.1.nX + 1, IsPVMRaw (p.2.QB.getD y []) p.1.1.nA p.2.dB p.2.k := by
  have hg : Primrec fun p : CheckCtx => p.1.1 := fst.comp fst
  have hr : Primrec fun p : CheckCtx => p.2 := snd
  have hnX : Primrec fun p : CheckCtx => p.1.1.nX + 1 := succ.comp (GameData.primrec_nX.comp hg)
  have hargs : Primrec fun z : CheckCtx × ℕ =>
      (z.1.2.QB.getD z.2 [], z.1.1.1.nA, z.1.2.dB, z.1.2.k) :=
    ((list_getD []).comp (RawStrategy.primrec_QB.comp (hr.comp fst)) snd).pair
      ((GameData.primrec_nA.comp (hg.comp fst)).pair
        ((RawStrategy.primrec_dB.comp (hr.comp fst)).pair (RawStrategy.primrec_k.comp (hr.comp fst))))
  have hbody : PrimrecRel fun (z : CheckCtx) (y : ℕ) =>
      IsPVMRaw (z.2.QB.getD y []) z.1.1.nA z.2.dB z.2.k :=
    primrecPred_isPVMRaw.comp hargs
  exact primrecPred_forall_lt hnX hbody

theorem primrecPred_checkVinner : PrimrecRel fun (z : CheckCtx × ℕ) (j : ℕ) =>
    ¬ GInt.Eq' (vget z.1.2.v (z.2 * z.1.2.dB + j)) GInt.zero := by
  have hr : Primrec fun z : (CheckCtx × ℕ) × ℕ => z.1.1.2 := (snd.comp fst).comp fst
  have hi : Primrec fun z : (CheckCtx × ℕ) × ℕ => z.1.2 := snd.comp fst
  have hj : Primrec fun z : (CheckCtx × ℕ) × ℕ => z.2 := snd
  have hidx := nat_add.comp (nat_mul.comp hi (RawStrategy.primrec_dB.comp hr)) hj
  have hvz := primrec_vget.comp ((RawStrategy.primrec_v.comp hr).pair hidx)
  have h := PrimrecPred.not (GInt.primrecRel_eq'.comp hvz (const GInt.zero))
  exact h.of_eq fun z => Iff.rfl

theorem primrecPred_checkVmid : PrimrecRel fun (p : CheckCtx) (i : ℕ) =>
    ∃ j < p.2.dB, ¬ GInt.Eq' (vget p.2.v (i * p.2.dB + j)) GInt.zero :=
  primrecPred_exists_lt (RawStrategy.primrec_dB.comp (snd.comp fst)) primrecPred_checkVinner

theorem primrecPred_checkV : PrimrecPred fun p : CheckCtx =>
    ∃ i < p.2.dA, ∃ j < p.2.dB, ¬ GInt.Eq' (vget p.2.v (i * p.2.dB + j)) GInt.zero :=
  primrecPred_exists_lt (RawStrategy.primrec_dA.comp snd) primrecPred_checkVmid

/-- The certificate check is primitive recursive. -/
theorem primrecPred_check :
    PrimrecPred fun p : CheckCtx => Check p.1.1 p.1.2.1 p.1.2.2 p.2 := by
  have hk : PrimrecPred fun p : CheckCtx => 0 < p.2.k :=
    nat_lt.comp (const 0) (RawStrategy.primrec_k.comp snd)
  have h := PrimrecPred.and hk (PrimrecPred.and primrecPred_checkA
    (PrimrecPred.and primrecPred_checkB (PrimrecPred.and primrecPred_checkV primrecPred_valueTest)))
  exact h.of_eq fun p => Iff.rfl

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.ValueApprox.RE -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The quantum value is approximable from below: the `val*` half of `lem:value-lower-approx`

`MIPRE.ValueApprox.rePred_lt_quantumValue`: the set of pairs `(g, p / q)` of a game
description and a nonnegative rational threshold with `val*(G_g) > p / q` is recursively
enumerable, in Mathlib's sense (`REPred`, the domain of a partial computable function).

The procedure is the one of statement (S) in the paper's proof of `cor:mip-re`, with exact
candidates: dovetail over the raw candidates `r` (`RawStrategy`, a `Primcodable` type) and halt
on the first that passes the primitive recursive check `Check g p q r`. Some candidate passes
iff `p / q < val*(G_g)` (`exists_check_iff`), so the search halts exactly on the members of the
set; the boundary case `val* = p / q` is correctly non-halting.

Thresholds are nonnegative rationals given as fractions `p / q` of naturals, as in the paper's
(S) (`t ∈ [0, 1]`); a negative threshold is trivial, since `val* ≥ 0`. For `q = 0` the real
number `p / q` is `0`, and the check tests `0 < val*` accordingly.
-/

namespace MIPRE.ValueApprox

open HaltingGameValue (GameData)

/-- A predicate of the form `∃ b, p a b` with `p` primitive recursive is recursively enumerable:
search over the codes of `b`. -/
theorem REPred.of_primrecRel_exists {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → β → Prop} (hp : PrimrecRel p) : REPred fun a => ∃ b, p a b := by
  obtain ⟨inst, hp⟩ := hp
  -- the search predicate: decode `n` and test
  let q : α × ℕ → Bool := fun x =>
    ((Encodable.decode x.2 : Option β).map fun b => @decide (p x.1 b) (inst (x.1, b))).getD false
  have hq : Primrec q :=
    Primrec.option_getD.comp
      (Primrec.option_map (Primrec.decode.comp Primrec.snd)
        (hp.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂)
      (Primrec.const false)
  have hpart : Partrec fun a : α => Nat.rfind fun n => (Part.some (q (a, n)) : Part Bool) :=
    Partrec.rfind (p := fun a n => (Part.some (q (a, n)) : Part Bool)) hq.to_comp.partrec
  refine hpart.dom_re.of_eq fun a => ?_
  refine (Nat.rfind_dom' (p := fun n => (Part.some (q (a, n)) : Part Bool))).trans ?_
  constructor
  · rintro ⟨n, hn, -⟩
    rw [Part.mem_some_iff] at hn
    revert hn
    simp only [q]
    cases h : (Encodable.decode n : Option β) with
    | none => simp
    | some b =>
      intro hb
      simp only [Option.map_some, Option.getD_some, Bool.true_eq, decide_eq_true_eq] at hb
      exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    refine ⟨Encodable.encode b, ?_, fun _ => trivial⟩
    rw [Part.mem_some_iff]
    simp [q, Encodable.encodek, hb]

/-- **The quantum value from below** (the `val*` half of `lem:value-lower-approx`): the pairs
`(g, (p, q))` with `p / q < val*(G_g)` form a recursively enumerable set. -/
theorem rePred_lt_quantumValue :
    REPred fun x : GameData × ℕ × ℕ => (x.2.1 : ℝ) / x.2.2 < quantumValue x.1.game := by
  have h : PrimrecRel fun (x : GameData × ℕ × ℕ) (r : RawStrategy) => Check x.1 x.2.1 x.2.2 r :=
    primrecPred_check
  exact (REPred.of_primrecRel_exists h).of_eq fun x => exists_check_iff x.1 x.2.1 x.2.2

end MIPRE.ValueApprox

end

/- MIPRE.Foundations.Cost.Toolkit -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The efficient computability toolkit

The efficient versions of the universal machine, the s-m-n theorem, and Kleene's
recursion theorem, in the ambient cost model — blueprint Section
`sec:rr-computability` (`lem:universal-tm`, `lem:smn`, `lem:kleene`), following
[MNY, Lemmas 2.1–2.3]. Mathlib has the computability halves for `Nat.Partrec.Code`
(`Nat.Partrec.Code.smn`, `eval_part`, `fixed_point`); everything with a time bound
is new.

Contents:

* `hardcode`: the **efficient s-m-n**. `hardcode p d = let_ (cons (const d) (var 0)) p`
  binds the pair `(d, input)` as the input of `p`. The witness makes [MNY, Lemma 2.2]
  quantitative and stronger than stated there: the time overhead is *additive and linear*
  in the sizes of `d` and of the input, and the description grows by exactly `d.size + 35`
  nodes (paper: polynomial). `smn_polyTime` is the runtime version — the map is itself
  polynomial-time computable in the model (`smnProg`, linear time) — generic in the type of
  the hardcoded value.
* `UniversalMachine` / `exists_efficient_universal` (`lem:universal-tm`): a fixed closed
  program `univ` that, on the pair `(encode c, v)`, halts exactly when `c` halts on `v`,
  with the same result and polynomial time overhead — packaged as data (the program and its
  overhead polynomial); its existence is proved in `Cost/Universal.lean` by a
  self-interpreter.
* `ClockedUniversalMachine` / `exists_clocked_universal`: the time-bounded variant ("run
  `c` on `v` for `k` steps"), used by the recursive compression argument and by the
  pipeline's deciders (introspection and repetition simulate other deciders under a budget).
* `efficient_fixed_point` (`lem:kleene`, in `Cost/Kleene.lean`): Kleene's recursion theorem
  for a polynomial-time map on programs, with the runs of the fixed point bounded by those
  of its image at polynomial overhead — proved from the universal machine and `hardcode`.

The statement shapes were audited against the proof of the recursive compression lemma
(`planning/compression-track.md`, K0): the universal machines are structures so that
downstream definitions can name the program and its polynomial without any sorried `def`;
the runtime s-m-n is generic in the hardcoded type; Kleene is stated in the one direction
the argument uses (see its docstring).

Effort notes (matching the blueprint's `\effortHard` on this section): the s-m-n lemmas
are elementary. The two universal-machine theorems are the hard core — a self-interpreter
of `Prog` written in `Prog` with polynomial overhead (`Cost/Interpreter.lean`,
`Cost/MachineBound.lean`, `Cost/Universal.lean`); this is the same kind of artifact as the
interpreter underlying the succinct Cook–Levin gateway (`thm:succinct-sat`), and the two
developments should share design.
-/

namespace MIPRE.Cost

open Polynomial

/-! ## The efficient s-m-n (blueprint `lem:smn`; [MNY, Lemma 2.2]) -/

/-- The s-m-n transformation: `hardcode p d` runs `p` on the pair `(d, input)`. -/
def hardcode (p : Prog) (d : Data) : Prog := .let_ (.cons (.const d) (.var 0)) p

theorem hardcode_wellScoped {p : Prog} (hp : p.WellScoped 1) (d : Data) :
    (hardcode p d).WellScoped 1 :=
  ⟨⟨trivial, Nat.zero_lt_one⟩, hp.mono (by omega) _⟩

/-- The run of the pairing prefix of `hardcode`. -/
theorem hardcode_prefix_eval (d x : Data) :
    Eval [x] (.cons (.const d) (.var 0)) (.cons d x) (d.size + (x.size + 1) + 1) :=
  .cons (.const _ _) (Eval.var_of_get (by simp))

/-- Efficient s-m-n, functional equation and forward time transfer: a run of `p` on
`cons d x` yields a run of `hardcode p d` on `x` with *additive, linear* overhead. -/
theorem hardcode_time {p : Prog} (hp : p.WellScoped 1) {d x r : Data} {t : ℕ}
    (h : p.Runs (.cons d x) r t) : (hardcode p d).Runs x r (t + d.size + x.size + 3) :=
  (Eval.let_ (hardcode_prefix_eval d x) (Eval.append_of_wellScoped h hp [x])).cast_cost
    (by omega)

/-- Efficient s-m-n, backward time transfer: runs of `hardcode p d` restrict to runs of
`p`. -/
theorem hardcode_time_rev {p : Prog} (hp : p.WellScoped 1) {d x r : Data} {t : ℕ}
    (h : (hardcode p d).Runs x r t) : ∃ t' ≤ t, p.Runs (.cons d x) r t' := by
  change Eval [x] (.let_ (.cons (.const d) (.var 0)) p) r t at h
  cases h with
  | let_ h₁ h₂ =>
    obtain ⟨rfl, -⟩ := h₁.deterministic (hardcode_prefix_eval d x)
    exact ⟨_, by omega,
      Eval.of_append_of_wellScoped (env := [.cons d x]) (extra := [x]) h₂ hp⟩

/-- The description of a hardcoded program, spelled out. -/
theorem toData_hardcode (p : Prog) (d : Data) :
    (hardcode p d).toData = .cons (.ofNat 4) (.cons (.cons (.ofNat 2)
      (.cons (.cons (.ofNat 6) d) (.cons .nil .nil))) p.toData) := rfl

/-- Efficient s-m-n, size: hardcoding adds exactly `d.size + 35` nodes to the description. -/
theorem hardcode_size (p : Prog) (d : Data) :
    esize (hardcode p d) = esize p + d.size + 35 := by
  simp only [Prog.esize_eq_size_toData, toData_hardcode, Data.size_cons, Data.size_ofNat,
    Data.size_nil]
  omega

/-- The program computing the s-m-n map on descriptions: from `(toData p, encode a)` it
assembles `toData (hardcode p (encode a))` — a fixed-shape tree around the two inputs. -/
def smnProg : Prog :=
  .elim 0 .nil (.cons (.const (.ofNat 4)) (.cons (.cons (.const (.ofNat 2))
    (.cons (.cons (.const (.ofNat 6)) (.var 1)) (.const (.cons .nil .nil)))) (.var 0)))

theorem smnProg_wellScoped : smnProg.WellScoped 1 := by simp [smnProg, Prog.WellScoped]

theorem smnProg_runs (x d : Data) :
    smnProg.Runs (.cons x d) (.cons (.ofNat 4) (.cons (.cons (.ofNat 2)
      (.cons (.cons (.ofNat 6) d) (.cons .nil .nil))) x)) (x.size + d.size + 38) := by
  have h := Eval.elim_cons (env := [Data.cons x d]) (i := 0) (n := .nil) (by simp)
    (Eval.cons (Eval.const _ (.ofNat 4)) (Eval.cons (Eval.cons (Eval.const _ (.ofNat 2))
      (Eval.cons (Eval.cons (Eval.const _ (.ofNat 6))
        (Eval.var_of_get (env := [x, d, Data.cons x d]) (i := 1) (v := d) (by simp)))
        (Eval.const _ (.cons .nil .nil))))
      (Eval.var_of_get (env := [x, d, Data.cons x d]) (i := 0) (v := x) (by simp))))
  exact h.cast_cost (by simp only [Data.size_ofNat, Data.size_cons, Data.size_nil]; omega)

/-- The s-m-n map as a polynomial-time function: `(p, a) ↦ hardcode p (encode a)`, computed
by `smnProg` in linear time. -/
noncomputable def PolyTimeFun.smn (α : Type*) [SizedEncoding α] :
    PolyTimeFun (Prog × α) Prog where
  toFun pa := hardcode pa.1 (encode pa.2)
  code := smnProg
  closed := smnProg_wellScoped
  timeBound := X + C 38
  computes := by
    rintro ⟨p, a⟩
    refine ⟨esize p + esize a + 38, ?_, smnProg_runs p.toData (encode a)⟩
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod]
    omega

@[simp] theorem PolyTimeFun.smn_apply (α : Type*) [SizedEncoding α] (p : Prog) (a : α) :
    PolyTimeFun.smn α (p, a) = hardcode p (encode a) := rfl

/-- The s-m-n map itself is polynomial-time computable *in the model* — the clause of
[MNY, Lemma 2.2] that the recursive compression argument uses at runtime (the
self-referential decider builds hardcoded programs while executing). The argument hardcodes
encoded programs and tuples, not only bit strings, hence the statement is generic in the
hardcoded type `α`. -/
theorem smn_polyTime (α : Type*) [SizedEncoding α] :
    ∃ S : PolyTimeFun (Prog × α) Prog,
      ∀ (p : Prog) (a : α), S (p, a) = hardcode p (encode a) :=
  ⟨PolyTimeFun.smn α, fun _ _ => rfl⟩

/-! ## The efficient universal machine (blueprint `lem:universal-tm`; [MNY, Lemma 2.1])

The two universal machines are *structures*: the program and its overhead polynomial are
fields, so that downstream definitions (deciders simulating other deciders under a budget;
the λ-bookkeeping of [JNVWY, §12.2], which chooses λ above the concrete overhead
polynomials) can refer to them as data. Their existence is proved in `Cost/Universal.lean`
(`selfUniversal`, `selfClockedUniversal`). -/

/-- **Efficient universal machine.** A fixed closed program `univ` simulating any `c` on
any `v` — with the same halting behavior and result — at polynomial time overhead in
`esize c + v.size + runtime`. Its input is the pair `(encode c, v)`. -/
structure UniversalMachine where
  /-- The universal program. -/
  univ : Prog
  /-- It is closed. -/
  closed : univ.WellScoped 1
  /-- The overhead polynomial. -/
  bound : Polynomial ℕ
  /-- A run of `c` yields a run of the simulation, with the same result, at polynomial
  overhead. -/
  time_le : ∀ (c : Prog) (v r : Data) (t : ℕ), c.Runs v r t →
    ∃ t' ≤ bound.eval (esize c + v.size + t), univ.Runs (.cons (encode c) v) r t'
  /-- The simulation halts only if the simulated program does, with the same result. -/
  halts_of : ∀ (c : Prog) (v r : Data) (t' : ℕ), univ.Runs (.cons (encode c) v) r t' →
    ∃ t, c.Runs v r t

/-! `exists_efficient_universal : Nonempty UniversalMachine` (blueprint `lem:universal-tm`)
is proved in `Cost/Universal.lean` by the self-interpreter. -/

open Classical in
/-- The result of running `c` on `v` for at most `k` cost, if it halts within the budget
(well-defined by `Eval.deterministic`). -/
noncomputable def evalWithin (c : Prog) (v : Data) (k : ℕ) : Option Data :=
  if h : ∃ r t, t ≤ k ∧ c.Runs v r t then some h.choose else none

theorem evalWithin_isSome_iff (c : Prog) (v : Data) (k : ℕ) :
    (evalWithin c v k).isSome = true ↔ ∃ r t, t ≤ k ∧ c.Runs v r t := by
  unfold evalWithin
  split <;> simp_all

/-- The value a clocked simulation returns: `cons (cons nil nil) r` ("halted, with result
`r`") on in-budget halting, and `nil` ("timeout") on budget exhaustion. -/
noncomputable def clockedResult (c : Prog) (v : Data) (k : ℕ) : Data :=
  match evalWithin c v k with
  | some r => .cons (.cons .nil .nil) r
  | none => .nil

/-- **Clocked universal machine**: total simulation under a step budget `k` (supplied in
unary), returning `clockedResult c v k` in time polynomial in the budget, the program size
and the input size. Its input is `(ofNat k, (encode c, v))`. This is the primitive with which
deciders of the pipeline run other deciders, and with which the recursive compression
argument runs "`e` for `log n` steps". -/
structure ClockedUniversalMachine where
  /-- The clocked universal program. -/
  univT : Prog
  /-- It is closed. -/
  closed : univT.WellScoped 1
  /-- The overhead polynomial. -/
  bound : Polynomial ℕ
  /-- Total, budget-bounded simulation. -/
  run : ∀ (c : Prog) (v : Data) (k : ℕ),
    ∃ t ≤ bound.eval (k + esize c + v.size),
      univT.Runs (.cons (.ofNat k) (.cons (encode c) v)) (clockedResult c v k) t

/-! `exists_clocked_universal : Nonempty ClockedUniversalMachine` (blueprint
`lem:universal-tm`) is proved in `Cost/Universal.lean` by the clocked self-interpreter. -/

/-! ## Efficient Kleene recursion

`efficient_fixed_point` (blueprint `lem:kleene`; [MNY, Lemma 2.3]) is proved in
`Cost/Kleene.lean` from `hardcode`, `smnProg` and a `UniversalMachine`. -/

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.Machine -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The evaluation machine

A small-step abstract machine (CEK style) for the ambient language: a configuration is a
control (a program to evaluate, or a value being returned), an environment and a stack of
continuation frames. It is the common core of the two "universal" artifacts of the
project:

* Mathlib-computability of ambient evaluation (`Cost/Partrec.lean`): the step function,
  transported to `Data`, is primitive recursive and evaluation is its `PFun.fix`;
* the self-interpreter of the ambient model in the ambient model (route β of the
  universal-machine gate): a program implementing the step function inside a `loop`.

The machine charges the cost of each `Eval` rule at a designated step (`stepCost`), so
that the accumulated cost of a run is exactly the cost of the `Eval` derivation. The two
directions of the correspondence are `eval_steps` (a derivation yields a run of the
machine) and `eval_of_steps` (a halting run of the machine yields a derivation).
-/

namespace MIPRE.Cost

namespace Machine

/-- Continuation frames. -/
inductive Frame
  /-- Evaluating the head of `cons h t`; next evaluate `t` in `env`. -/
  | cons1 (t : Prog) (env : Env)
  /-- The head value `a` of a `cons`; next return `cons a v`. -/
  | cons2 (a : Data)
  /-- Evaluating the binding of `let_ e b`; next evaluate `b` in `v :: env`. -/
  | let1 (b : Prog) (env : Env)
  /-- Evaluating the body of `loop b` in `env`; next dispatch on the value. -/
  | loop1 (b : Prog) (env : Env)
  deriving DecidableEq

/-- The control: a program to evaluate, or a value being returned. -/
inductive Ctrl
  | ev (p : Prog)
  | ret (v : Data)
  deriving DecidableEq

/-- Configurations. -/
structure Cfg where
  ctrl : Ctrl
  env : Env
  kont : List Frame
  deriving DecidableEq

/-- One step of the machine. Final configurations (a value with an empty stack) are fixed. -/
def step : Cfg → Cfg
  | ⟨.ev (.var i), env, k⟩ => ⟨.ret (env.get i), env, k⟩
  | ⟨.ev .nil, env, k⟩ => ⟨.ret .nil, env, k⟩
  | ⟨.ev (.const d), env, k⟩ => ⟨.ret d, env, k⟩
  | ⟨.ev (.cons h t), env, k⟩ => ⟨.ev h, env, .cons1 t env :: k⟩
  | ⟨.ev (.elim i n c), env, k⟩ =>
    match env.get i with
    | .nil => ⟨.ev n, env, k⟩
    | .cons a b => ⟨.ev c, a :: b :: env, k⟩
  | ⟨.ev (.let_ e b), env, k⟩ => ⟨.ev e, env, .let1 b env :: k⟩
  | ⟨.ev (.loop b), env, k⟩ => ⟨.ev b, env, .loop1 b env :: k⟩
  | ⟨.ret v, env, []⟩ => ⟨.ret v, env, []⟩
  | ⟨.ret v, _, .cons1 t env :: k⟩ => ⟨.ev t, env, .cons2 v :: k⟩
  | ⟨.ret v, env, .cons2 a :: k⟩ => ⟨.ret (.cons a v), env, k⟩
  | ⟨.ret v, _, .let1 b env :: k⟩ => ⟨.ev b, v :: env, k⟩
  | ⟨.ret v, _, .loop1 b env :: k⟩ =>
    match v with
    | .nil => ⟨.ret .nil, env, k⟩
    | .cons .nil r => ⟨.ret r, env, k⟩
    | .cons (.cons _ _) v' => ⟨.ev b, v' :: env.tail, .loop1 b (v' :: env.tail) :: k⟩

/-- The `Eval` cost charged at a step: the rule's own unit (plus the size of the value
read, for `var` and `const`); `loop` rules are charged when the body's value is
dispatched. -/
def stepCost : Cfg → ℕ
  | ⟨.ev (.var i), env, _⟩ => (env.get i).size + 1
  | ⟨.ev .nil, _, _⟩ => 1
  | ⟨.ev (.const d), _, _⟩ => d.size
  | ⟨.ev (.cons _ _), _, _⟩ => 1
  | ⟨.ev (.elim _ _ _), _, _⟩ => 1
  | ⟨.ev (.let_ _ _), _, _⟩ => 1
  | ⟨.ev (.loop _), _, _⟩ => 0
  | ⟨.ret _, _, .loop1 _ _ :: _⟩ => 1
  | ⟨.ret _, _, _⟩ => 0

/-- The cost accumulated over `n` steps. -/
def costSum (c : Cfg) : ℕ → ℕ
  | 0 => 0
  | n + 1 => stepCost c + costSum (step c) n

/-- `Steps c N c' t`: `N` steps lead from `c` to `c'`, accumulating cost `t`. -/
def Steps (c : Cfg) (N : ℕ) (c' : Cfg) (t : ℕ) : Prop :=
  step^[N] c = c' ∧ costSum c N = t

theorem costSum_add (c : Cfg) (m n : ℕ) :
    costSum c (m + n) = costSum c m + costSum (step^[m] c) n := by
  induction m generalizing c with
  | zero => simp [costSum]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, costSum, ih (step c), costSum,
      Function.iterate_succ_apply]
    omega

namespace Steps

theorem one (c : Cfg) : Steps c 1 (step c) (stepCost c) := ⟨rfl, by simp [costSum]⟩

theorem trans {c₁ c₂ c₃ : Cfg} {m n t₁ t₂ : ℕ} (h₁ : Steps c₁ m c₂ t₁) (h₂ : Steps c₂ n c₃ t₂) :
    Steps c₁ (m + n) c₃ (t₁ + t₂) := by
  obtain ⟨h₁, c₁'⟩ := h₁
  obtain ⟨h₂, c₂'⟩ := h₂
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]
  · rw [costSum_add, h₁, c₁', c₂']

theorem cast {c c' : Cfg} {N t t' : ℕ} (h : Steps c N c' t) (e : t = t') : Steps c N c' t' :=
  e ▸ h

theorem of_succ {c c' : Cfg} {N t : ℕ} (h : Steps c (N + 1) c' t) :
    ∃ t', t = stepCost c + t' ∧ Steps (step c) N c' t' := by
  obtain ⟨h, hc⟩ := h
  refine ⟨costSum (step c) N, ?_, ?_, rfl⟩
  · rw [← hc, costSum]
  · rw [← h, Function.iterate_succ_apply]

theorem ne_zero {p : Prog} {env : Env} {k : List Frame} {N : ℕ} {r : Data} {e : Env} {t : ℕ}
    (h : Steps ⟨.ev p, env, k⟩ N ⟨.ret r, e, k⟩ t) : N ≠ 0 := by
  rintro rfl
  obtain ⟨h, -⟩ := h
  simp at h

end Steps

/-! ## Forward: derivations give machine runs -/

theorem eval_steps {env : Env} {p : Prog} {r : Data} {t : ℕ} (h : Eval env p r t)
    (k : List Frame) :
    ∃ N env', Steps ⟨.ev p, env, k⟩ N ⟨.ret r, env', k⟩ t := by
  induction h generalizing k with
  | var env i => exact ⟨1, env, Steps.one _⟩
  | nil env => exact ⟨1, env, Steps.one _⟩
  | const env d => exact ⟨1, env, Steps.one _⟩
  | cons h₁ h₂ ih₁ ih₂ =>
    rename_i env h t a b s u
    obtain ⟨N₁, e₁, h₁⟩ := ih₁ (.cons1 t env :: k)
    obtain ⟨N₂, e₂, h₂⟩ := ih₂ (.cons2 a :: k)
    have := (((Steps.one ⟨.ev (.cons h t), env, k⟩).trans h₁).trans
      ((Steps.one ⟨.ret a, e₁, .cons1 t env :: k⟩).trans h₂)).trans
      (Steps.one ⟨.ret b, e₂, .cons2 a :: k⟩)
    exact ⟨_, e₂, this.cast (by simp [stepCost]; omega)⟩
  | elim_nil hget h₁ ih =>
    rename_i env i n c r t
    obtain ⟨N, e, h⟩ := ih k
    have h0 : Steps ⟨.ev (.elim i n c), env, k⟩ 1 ⟨.ev n, env, k⟩ 1 := by
      have := Steps.one ⟨.ev (.elim i n c), env, k⟩
      simp only [step, stepCost, hget] at this
      exact this
    exact ⟨_, e, (h0.trans h).cast (by omega)⟩
  | elim_cons hget h₁ ih =>
    rename_i env i n c a b r t
    obtain ⟨N, e, h⟩ := ih k
    have h0 : Steps ⟨.ev (.elim i n c), env, k⟩ 1 ⟨.ev c, a :: b :: env, k⟩ 1 := by
      have := Steps.one ⟨.ev (.elim i n c), env, k⟩
      simp only [step, stepCost, hget] at this
      exact this
    exact ⟨_, e, (h0.trans h).cast (by omega)⟩
  | let_ h₁ h₂ ih₁ ih₂ =>
    rename_i env e b v r s t
    obtain ⟨N₁, e₁, h₁⟩ := ih₁ (.let1 b env :: k)
    obtain ⟨N₂, e₂, h₂⟩ := ih₂ k
    have := (((Steps.one ⟨.ev (.let_ e b), env, k⟩).trans h₁).trans
      (Steps.one ⟨.ret v, e₁, .let1 b env :: k⟩)).trans h₂
    exact ⟨_, e₂, this.cast (by simp [stepCost]; omega)⟩
  | loop_nil h₁ ih =>
    rename_i env b t
    obtain ⟨N, e, h⟩ := ih (.loop1 b env :: k)
    have := ((Steps.one ⟨.ev (.loop b), env, k⟩).trans h).trans
      (Steps.one ⟨.ret .nil, e, .loop1 b env :: k⟩)
    exact ⟨_, env, this.cast (by simp [stepCost])⟩
  | loop_stop h₁ ih =>
    rename_i env b r t
    obtain ⟨N, e, h⟩ := ih (.loop1 b env :: k)
    have := ((Steps.one ⟨.ev (.loop b), env, k⟩).trans h).trans
      (Steps.one ⟨.ret (.cons .nil r), e, .loop1 b env :: k⟩)
    exact ⟨_, env, this.cast (by simp [stepCost])⟩
  | loop_step h₁ h₂ ih₁ ih₂ =>
    rename_i env b x y v r s t
    obtain ⟨N₁, e₁, h₁⟩ := ih₁ (.loop1 b env :: k)
    obtain ⟨N₂, e₂, h₂⟩ := ih₂ k
    -- the recursive run starts with the (free) `loop` step
    obtain ⟨N₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₂.ne_zero
    obtain ⟨t₂, ht₂, h₂'⟩ := h₂.of_succ
    have := (((Steps.one ⟨.ev (.loop b), env, k⟩).trans h₁).trans
      (Steps.one ⟨.ret (.cons (.cons x y) v), e₁, .loop1 b env :: k⟩)).trans h₂'
    exact ⟨_, e₂, this.cast (by simp only [stepCost] at ht₂ ⊢; omega)⟩

/-! ## Backward: halting runs give derivations -/

/-- A final configuration: a value with an empty stack. -/
def IsFinal (c : Cfg) : Prop := ∃ r e, c = ⟨.ret r, e, []⟩

theorem eval_of_steps : ∀ (N : ℕ) (p : Prog) (env : Env) (k : List Frame) (r : Data) (e : Env),
    step^[N] ⟨.ev p, env, k⟩ = ⟨.ret r, e, []⟩ →
    ∃ r' t M e' N', N = M + N' ∧ Eval env p r' t ∧ Steps ⟨.ev p, env, k⟩ M ⟨.ret r', e', k⟩ t := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  intro p env k r e hN
  -- one step is always taken
  obtain ⟨N₀, rfl⟩ : ∃ N₀, N = N₀ + 1 := by
    cases N with
    | zero => simp at hN
    | succ N₀ => exact ⟨N₀, rfl⟩
  rw [Function.iterate_succ_apply] at hN
  cases p with
  | var i =>
    exact ⟨env.get i, _, 1, env, N₀, by omega, Eval.var env i, Steps.one _⟩
  | nil => exact ⟨.nil, 1, 1, env, N₀, by omega, Eval.nil env, Steps.one _⟩
  | const d => exact ⟨d, d.size, 1, env, N₀, by omega, Eval.const env d, Steps.one _⟩
  | cons h t =>
    simp only [step] at hN
    obtain ⟨r₁, t₁, M₁, e₁, N₁, hN₁, h₁, s₁⟩ := ih N₀ (by omega) h env (.cons1 t env :: k) r e hN
    -- the remaining run starts from the return to the `cons1` frame
    have hrest : step^[N₁] ⟨.ret r₁, e₁, .cons1 t env :: k⟩ = ⟨.ret r, e, []⟩ := by
      rw [hN₁, Nat.add_comm, Function.iterate_add_apply, s₁.1] at hN
      exact hN
    obtain ⟨N₂, rfl⟩ : ∃ N₂, N₁ = N₂ + 1 := by
      cases N₁ with
      | zero => simp at hrest
      | succ N₂ => exact ⟨N₂, rfl⟩
    rw [Function.iterate_succ_apply] at hrest
    simp only [step] at hrest
    obtain ⟨r₂, t₂, M₂, e₂, N₃, hN₃, h₂, s₂⟩ := ih N₂ (by omega) t env (.cons2 r₁ :: k) r e hrest
    have hrest₂ : step^[N₃] ⟨.ret r₂, e₂, .cons2 r₁ :: k⟩ = ⟨.ret r, e, []⟩ := by
      rw [hN₃, Nat.add_comm, Function.iterate_add_apply, s₂.1] at hrest
      exact hrest
    obtain ⟨N₄, rfl⟩ : ∃ N₄, N₃ = N₄ + 1 := by
      cases N₃ with
      | zero => simp at hrest₂
      | succ N₄ => exact ⟨N₄, rfl⟩
    refine ⟨.cons r₁ r₂, t₁ + t₂ + 1, 1 + M₁ + (1 + M₂) + 1, e₂, N₄, by omega,
      Eval.cons h₁ h₂, ?_⟩
    have := (((Steps.one ⟨.ev (.cons h t), env, k⟩).trans s₁).trans
      ((Steps.one ⟨.ret r₁, e₁, .cons1 t env :: k⟩).trans s₂)).trans
      (Steps.one ⟨.ret r₂, e₂, .cons2 r₁ :: k⟩)
    exact this.cast (by simp [stepCost]; omega)
  | elim i n c =>
    rcases hget : env.get i with _ | ⟨a, b⟩
    · simp only [step, hget] at hN
      obtain ⟨r₁, t₁, M₁, e₁, N₁, hN₁, h₁, s₁⟩ := ih N₀ (by omega) n env k r e hN
      refine ⟨r₁, t₁ + 1, 1 + M₁, e₁, N₁, by omega, Eval.elim_nil hget h₁, ?_⟩
      have h0 : Steps ⟨.ev (.elim i n c), env, k⟩ 1 ⟨.ev n, env, k⟩ 1 := by
        have := Steps.one ⟨.ev (.elim i n c), env, k⟩
        simp only [step, stepCost, hget] at this
        exact this
      exact (h0.trans s₁).cast (by omega)
    · simp only [step, hget] at hN
      obtain ⟨r₁, t₁, M₁, e₁, N₁, hN₁, h₁, s₁⟩ :=
        ih N₀ (by omega) c (a :: b :: env) k r e hN
      refine ⟨r₁, t₁ + 1, 1 + M₁, e₁, N₁, by omega, Eval.elim_cons hget h₁, ?_⟩
      have h0 : Steps ⟨.ev (.elim i n c), env, k⟩ 1 ⟨.ev c, a :: b :: env, k⟩ 1 := by
        have := Steps.one ⟨.ev (.elim i n c), env, k⟩
        simp only [step, stepCost, hget] at this
        exact this
      exact (h0.trans s₁).cast (by omega)
  | let_ e' b =>
    simp only [step] at hN
    obtain ⟨r₁, t₁, M₁, e₁, N₁, hN₁, h₁, s₁⟩ := ih N₀ (by omega) e' env (.let1 b env :: k) r e hN
    have hrest : step^[N₁] ⟨.ret r₁, e₁, .let1 b env :: k⟩ = ⟨.ret r, e, []⟩ := by
      rw [hN₁, Nat.add_comm, Function.iterate_add_apply, s₁.1] at hN
      exact hN
    obtain ⟨N₂, rfl⟩ : ∃ N₂, N₁ = N₂ + 1 := by
      cases N₁ with
      | zero => simp at hrest
      | succ N₂ => exact ⟨N₂, rfl⟩
    rw [Function.iterate_succ_apply] at hrest
    simp only [step] at hrest
    obtain ⟨r₂, t₂, M₂, e₂, N₃, hN₃, h₂, s₂⟩ := ih N₂ (by omega) b (r₁ :: env) k r e hrest
    refine ⟨r₂, t₁ + t₂ + 1, 1 + M₁ + 1 + M₂, e₂, N₃, by omega, Eval.let_ h₁ h₂, ?_⟩
    have := (((Steps.one ⟨.ev (.let_ e' b), env, k⟩).trans s₁).trans
      (Steps.one ⟨.ret r₁, e₁, .let1 b env :: k⟩)).trans s₂
    exact this.cast (by simp [stepCost]; omega)
  | loop b =>
    simp only [step] at hN
    obtain ⟨r₁, t₁, M₁, e₁, N₁, hN₁, h₁, s₁⟩ := ih N₀ (by omega) b env (.loop1 b env :: k) r e hN
    have hrest : step^[N₁] ⟨.ret r₁, e₁, .loop1 b env :: k⟩ = ⟨.ret r, e, []⟩ := by
      rw [hN₁, Nat.add_comm, Function.iterate_add_apply, s₁.1] at hN
      exact hN
    obtain ⟨N₂, rfl⟩ : ∃ N₂, N₁ = N₂ + 1 := by
      cases N₁ with
      | zero => simp at hrest
      | succ N₂ => exact ⟨N₂, rfl⟩
    rw [Function.iterate_succ_apply] at hrest
    rcases r₁ with _ | ⟨_ | ⟨x, y⟩, v⟩
    · -- `loop_nil`
      simp only [step] at hrest
      refine ⟨.nil, t₁ + 1, 1 + M₁ + 1, env, N₂, by omega, Eval.loop_nil h₁, ?_⟩
      have := ((Steps.one ⟨.ev (.loop b), env, k⟩).trans s₁).trans
        (Steps.one ⟨.ret .nil, e₁, .loop1 b env :: k⟩)
      exact this.cast (by simp [stepCost])
    · -- `loop_stop`
      simp only [step] at hrest
      refine ⟨v, t₁ + 1, 1 + M₁ + 1, env, N₂, by omega, Eval.loop_stop h₁, ?_⟩
      have := ((Steps.one ⟨.ev (.loop b), env, k⟩).trans s₁).trans
        (Steps.one ⟨.ret (.cons .nil v), e₁, .loop1 b env :: k⟩)
      exact this.cast (by simp [stepCost])
    · -- `loop_step`: the continuation is the `loop` at the new environment
      simp only [step] at hrest
      have hrest' : step^[N₂ + 1] ⟨.ev (.loop b), v :: env.tail, k⟩ = ⟨.ret r, e, []⟩ := by
        rw [Function.iterate_succ_apply]
        exact hrest
      have hM₁ := s₁.ne_zero
      obtain ⟨r₂, t₂, M₂, e₂, N₃, hN₃, h₂, s₂⟩ :=
        ih (N₂ + 1) (by omega) (.loop b) (v :: env.tail) k r e hrest'
      obtain ⟨M₂', rfl⟩ := Nat.exists_eq_succ_of_ne_zero s₂.ne_zero
      obtain ⟨t₂', ht₂', s₂'⟩ := s₂.of_succ
      refine ⟨r₂, t₁ + t₂ + 1, 1 + M₁ + 1 + M₂', e₂, N₃, by omega, Eval.loop_step h₁ h₂, ?_⟩
      have := (((Steps.one ⟨.ev (.loop b), env, k⟩).trans s₁).trans
        (Steps.one ⟨.ret (.cons (.cons x y) v), e₁, .loop1 b env :: k⟩)).trans s₂'
      refine this.cast ?_
      simp only [stepCost] at ht₂' ⊢
      omega

/-- The two directions together: `p` on `x` halts with `r` iff the machine started at
`⟨ev p, [x], []⟩` reaches the final configuration with value `r`. -/
theorem halts_iff (p : Prog) (x r : Data) :
    (∃ t, p.Runs x r t) ↔ ∃ N e, step^[N] ⟨.ev p, [x], []⟩ = ⟨.ret r, e, []⟩ := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨N, e, hs⟩ := eval_steps h []
    exact ⟨N, e, hs.1⟩
  · rintro ⟨N, e, h⟩
    obtain ⟨r', t, M, e', N', hN, hev, hs⟩ := eval_of_steps N p [x] [] r e h
    -- the final configuration is fixed, so `r' = r`
    have hfix : ∀ n, step^[n] (⟨.ret r', e', []⟩ : Cfg) = ⟨.ret r', e', []⟩ := fun n =>
      Function.iterate_fixed rfl n
    rw [hN, Nat.add_comm, Function.iterate_add_apply, hs.1, hfix] at h
    obtain rfl := Ctrl.ret.inj (Cfg.mk.inj h).1
    exact ⟨t, hev⟩

end Machine

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.MachineData -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The evaluation machine on data

Configurations of the evaluation machine (`Cost/Machine.lean`) encoded as `Data`
(`Machine.Cfg.toData`), and the step function transported to `Data` (`Machine.stepData`),
defined by the first-order operations `left`, `right`, `cons`, `unaryToNat`, `getList`
only — so that it is primitive recursive (`Cost/Partrec.lean`) and implementable by a
program of the ambient model (the self-interpreter). The correspondence is
`stepData_toData : stepData c.toData = (step c).toData`.

Encoding: a control is `cons nil (toData p)` ("evaluate `p`") or `cons (cons nil nil) v`
("return `v`"); a configuration is `cons ctrl (cons env kont)` with the environment and the
stack as `cons`-chains; a frame is `cons (ofNat tag) payload` with tags `0`–`3` for
`cons1 t env` (payload `cons t env`), `cons2 a` (payload `a`), `let1 b env`, `loop1 b env`.
-/

namespace MIPRE.Cost

namespace Machine

/-! ## Encoding -/

/-- The control "evaluate the program `p`" (as data). -/
def evD (p : Data) : Data := .cons .nil p

/-- The control "return the value `v`". -/
def retD (v : Data) : Data := .cons (.cons .nil .nil) v

/-- Controls as data. -/
def Ctrl.toData : Ctrl → Data
  | .ev p => evD p.toData
  | .ret v => retD v

/-- Frames as data. -/
def Frame.toData : Frame → Data
  | .cons1 t env => .cons (.ofNat 0) (.cons t.toData (.list env))
  | .cons2 a => .cons (.ofNat 1) a
  | .let1 b env => .cons (.ofNat 2) (.cons b.toData (.list env))
  | .loop1 b env => .cons (.ofNat 3) (.cons b.toData (.list env))

/-- Configurations as data. -/
def Cfg.toData (c : Cfg) : Data :=
  .cons c.ctrl.toData (.cons (.list c.env) (.list (c.kont.map Frame.toData)))

/-- The initial configuration for the program `p` (as data) on the input `x`. -/
def initData (p x : Data) : Data := .cons (evD p) (.cons (.cons x .nil) .nil)

theorem initData_eq (p : Prog) (x : Data) : initData p.toData x = Cfg.toData ⟨.ev p, [x], []⟩ :=
  rfl

/-- Final configurations, as data: a returned value with an empty stack. -/
def IsFinalD (d : Data) : Prop := d.left.left ≠ .nil ∧ d.right.right = .nil

instance : DecidablePred IsFinalD := fun d => by unfold IsFinalD; infer_instance

/-- The value of a final configuration. -/
def resultD (d : Data) : Data := d.left.right

theorem isFinalD_toData (c : Cfg) : IsFinalD c.toData ↔ ∃ r e, c = ⟨.ret r, e, []⟩ := by
  obtain ⟨ctrl, env, kont⟩ := c
  cases ctrl with
  | ev p =>
    simp [IsFinalD, Cfg.toData, Ctrl.toData, evD]
  | ret v =>
    cases kont with
    | nil => simp [IsFinalD, Cfg.toData, Ctrl.toData, retD]
    | cons f k => simp [IsFinalD, Cfg.toData, Ctrl.toData, retD]

theorem resultD_toData (r : Data) (e : Env) : resultD (Cfg.toData ⟨.ret r, e, []⟩) = r := rfl

/-! ## The step function on data -/

/-- The step on "evaluate `p`" with environment `env` and stack `kont`. -/
def stepEv (p env kont : Data) : Data :=
  if Data.unaryToNat p.left = 0 then
    .cons (retD (Data.getList env (Data.unaryToNat p.right))) (.cons env kont)
  else if Data.unaryToNat p.left = 1 then .cons (retD .nil) (.cons env kont)
  else if Data.unaryToNat p.left = 2 then
    .cons (evD p.right.left) (.cons env (.cons (.cons (.ofNat 0) (.cons p.right.right env)) kont))
  else if Data.unaryToNat p.left = 3 then
    if Data.getList env (Data.unaryToNat p.right.left) = .nil then
      .cons (evD p.right.right.left) (.cons env kont)
    else
      .cons (evD p.right.right.right)
        (.cons (.cons (Data.getList env (Data.unaryToNat p.right.left)).left
          (.cons (Data.getList env (Data.unaryToNat p.right.left)).right env)) kont)
  else if Data.unaryToNat p.left = 4 then
    .cons (evD p.right.left) (.cons env (.cons (.cons (.ofNat 2) (.cons p.right.right env)) kont))
  else if Data.unaryToNat p.left = 5 then
    .cons (evD p.right) (.cons env (.cons (.cons (.ofNat 3) (.cons p.right env)) kont))
  else .cons (retD p.right) (.cons env kont)

/-- The step on "return `v`" with environment `env` and stack `kont`. -/
def stepRet (v env kont : Data) : Data :=
  if kont = .nil then .cons (retD v) (.cons env kont)
  else if Data.unaryToNat kont.left.left = 0 then
    .cons (evD kont.left.right.left)
      (.cons kont.left.right.right (.cons (.cons (.ofNat 1) v) kont.right))
  else if Data.unaryToNat kont.left.left = 1 then
    .cons (retD (.cons kont.left.right v)) (.cons env kont.right)
  else if Data.unaryToNat kont.left.left = 2 then
    .cons (evD kont.left.right.left) (.cons (.cons v kont.left.right.right) kont.right)
  else if v = .nil then .cons (retD .nil) (.cons kont.left.right.right kont.right)
  else if v.left = .nil then .cons (retD v.right) (.cons kont.left.right.right kont.right)
  else
    .cons (evD kont.left.right.left)
      (.cons (.cons v.right kont.left.right.right.right)
        (.cons (.cons (.ofNat 3)
          (.cons kont.left.right.left (.cons v.right kont.left.right.right.right)))
          kont.right))

/-- The step function on data. -/
def stepData (d : Data) : Data :=
  if d.left.left = .nil then stepEv d.left.right d.right.left d.right.right
  else stepRet d.left.right d.right.left d.right.right

theorem right_list (l : List Data) : (Data.list l).right = Data.list l.tail := by
  cases l <;> rfl

/-- The step on data agrees with the machine. -/
theorem stepData_toData (c : Cfg) : stepData c.toData = (step c).toData := by
  obtain ⟨ctrl, env, kont⟩ := c
  cases ctrl with
  | ev p =>
    cases p with
    | var i =>
      simp [stepData, Cfg.toData, Ctrl.toData, evD, retD, stepEv, Prog.toData, step,
        Data.getList_list]
    | nil => simp [stepData, Cfg.toData, Ctrl.toData, evD, retD, stepEv, Prog.toData, step]
    | const d => simp [stepData, Cfg.toData, Ctrl.toData, evD, retD, stepEv, Prog.toData, step]
    | cons h t =>
      simp [stepData, Cfg.toData, Ctrl.toData, evD, stepEv, Prog.toData, step, Frame.toData]
    | elim i n c =>
      rcases hget : env.get i with _ | ⟨a, b⟩
      · simp [stepData, Cfg.toData, Ctrl.toData, evD, stepEv, Prog.toData, step,
          Data.getList_list, hget]
      · simp [stepData, Cfg.toData, Ctrl.toData, evD, stepEv, Prog.toData, step,
          Data.getList_list, hget]
    | let_ e b =>
      simp [stepData, Cfg.toData, Ctrl.toData, evD, stepEv, Prog.toData, step, Frame.toData]
    | loop b =>
      simp [stepData, Cfg.toData, Ctrl.toData, evD, stepEv, Prog.toData, step, Frame.toData]
  | ret v =>
    cases kont with
    | nil => simp [stepData, Cfg.toData, Ctrl.toData, retD, stepRet, step]
    | cons f k =>
      cases f with
      | cons1 t env' =>
        simp [stepData, Cfg.toData, Ctrl.toData, evD, retD, stepRet, step, Frame.toData]
      | cons2 a =>
        simp [stepData, Cfg.toData, Ctrl.toData, retD, stepRet, step, Frame.toData]
      | let1 b env' =>
        simp [stepData, Cfg.toData, Ctrl.toData, evD, retD, stepRet, step, Frame.toData]
      | loop1 b env' =>
        rcases v with _ | ⟨_ | ⟨x, y⟩, v'⟩
        · simp [stepData, Cfg.toData, Ctrl.toData, retD, stepRet, step, Frame.toData]
        · simp [stepData, Cfg.toData, Ctrl.toData, retD, stepRet, step, Frame.toData]
        · simp [stepData, Cfg.toData, Ctrl.toData, evD, retD, stepRet, step, Frame.toData,
            right_list]

theorem iterate_stepData_toData (c : Cfg) (N : ℕ) :
    stepData^[N] c.toData = (step^[N] c).toData := by
  induction N generalizing c with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepData_toData, ih]

end Machine

end MIPRE.Cost

end


