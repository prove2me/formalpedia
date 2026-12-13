-- Prove2me | Definitions.hex_6a.hex_f9.Def_DSubmissionAdaptiveNativePackedWalshGauge
-- name    : DSubmissionAdaptiveNativePackedWalshGauge
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:42:11.186998+00:00
-- url     : https://prove2.me/theorems/6af9e69d-9202-5a92-a677-ff3e0a33f7d6
-- title:
--   D module Submission.AdaptiveNative.PackedWalshGauge
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_48.hex_0d.Def_DSubmissionAdaptiveNativePairedWalshProduct
import Definitions.hex_64.hex_f7.Def_DSubmissionAdaptiveNativeLinearAuxiliaryMatrixRAM
import Definitions.hex_17.hex_6f.Def_DSubmissionAdaptiveNativePackedMiddleSemantics

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Physical order of the packed paired Walsh gauge

Columns use the verifier's low-bit-first address convention. Within a
column the left half occupies the low bits. This is the exact numeric
ordering of the gauge table and the paired-query router.
-/

namespace AdaptiveDFT.PackedWalshGauge
open OAI.PowerSaving OAI.PowerSaving.Binary Finset Matrix
open PairedWalshProduct (Address left right phase swap)
open MiddleGaugeTableRAM (table digits volume parity)
noncomputable section

abbrev Half (H f : ℕ) := Fin f × Fin H

def axis (H f : ℕ) : Half H f ⊕ Half H f ≃ Fin (2*H*f) :=
  (Equiv.prodSumDistrib (Fin f) (Fin H) (Fin H)).symm.trans
    ((Equiv.prodCongr (Equiv.refl (Fin f)) finSumFinEquiv).trans
      (finProdFinEquiv.trans (finCongr (by ring))))

theorem axis_left (H f : ℕ) (c : Fin f) (i : Fin H) :
    (axis H f (.inl (c,i))).val = c.val*(2*H)+i.val := by
  simp [axis,finProdFinEquiv,two_mul]
  ring

theorem axis_right (H f : ℕ) (c : Fin f) (i : Fin H) :
    (axis H f (.inr (c,i))).val = c.val*(2*H)+H+i.val := by
  simp [axis,finProdFinEquiv,two_mul,add_assoc]
  ring

def reaxis (H f : ℕ) : Address (Half H f) ≃ Bits (2*H*f) where
  toFun x := x ∘ (axis H f).symm
  invFun x := x ∘ axis H f
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

def location (H f : ℕ) (x : Address (Half H f)) :=
  (bits (2*H*f)).loc (reaxis H f x)

def digitWord {H f : ℕ} (x : Address (Half H f)) (c : Fin f) :=
  (bits H).loc (fun i => left x (c,i)) + 2^H*(bits H).loc (fun i => right x (c,i))

theorem volume_pow (H : ℕ) : volume H = 2^(2*H) := by
  rw [MiddleGaugeTableRAM.volume,two_mul,pow_add]

theorem location_columns (H f : ℕ) (x : Address (Half H f)) :
    location H f x = ∑ c, digitWord x c*(volume H)^c.val := by
  unfold location
  rw [bits_loc,←Equiv.sum_comp (axis H f)]
  simp only [reaxis,Equiv.coe_fn_mk,Function.comp_apply,Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,←sum_add_distrib]
  apply sum_congr rfl
  intro c _
  have hl (i : Fin H) : 2^((axis H f (.inl (c,i))).val) =
      (volume H)^c.val * 2^i.val := by
    rw [axis_left,volume_pow,pow_add,←pow_mul,Nat.mul_comm c.val]
  have hr (i : Fin H) : 2^((axis H f (.inr (c,i))).val) =
      (volume H)^c.val * 2^H * 2^i.val := by
    rw [axis_right,volume_pow,pow_add,pow_add,←pow_mul,Nat.mul_comm c.val]
  simp only [hl,hr,digitWord,bits_loc,left,right]
  simp_rw [Nat.add_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

theorem digit_bound {H f : ℕ} (x : Address (Half H f)) (c : Fin f) :
    digitWord x c < (digits H).len := by
  change digitWord x c<volume H
  unfold digitWord MiddleGaugeTableRAM.volume
  rw [add_comm, Nat.mul_comm (2^H)]
  exact DigitArith.lt_join ((bits H).bd _) ((bits H).bd _)

theorem digit_exact {H f : ℕ} (x : Address (Half H f)) (c : Fin f) :
    (digits H).look (digitWord x c) (0,0) =
      (digitWord (swap x) c, (dot (fun i => left x (c,i)) (fun i => right x (c,i))).val) := by
  unfold digitWord
  rw [MiddleGaugeTableRAM.digit_at (H := H) ((bits H).bd _) ((bits H).bd _)]
  exact Prod.ext rfl (LinearAuxiliaryMatrixRAM.parity_pack _ _)

def lowPart {H f : ℕ} (x : Address (Half H (f+1))) : Address (Half H f) :=
  Sum.elim (fun c => left x (c.1.castSucc,c.2)) (fun c => right x (c.1.castSucc,c.2))

theorem location_succ (H f : ℕ) (x : Address (Half H (f+1))) :
    location H (f+1) x =
      digitWord x (Fin.last f)*(table H f).len+location H f (lowPart x) := by
  rw [location_columns,location_columns,Fin.sum_univ_castSucc,
    MiddleGaugeTableRAM.table_len,volume_pow,←pow_mul]
  change (∑ c : Fin f, digitWord (lowPart x) c*(2^(2*H))^c.val)+
      digitWord x (Fin.last f)*2^(2*H*f) = _
  ac_rfl

theorem phase_columns (H f : ℕ) (x : Address (Half H f)) :
    phase x = ∑ c, dot (fun i => left x (c,i)) (fun i => right x (c,i)) := by
  unfold PairedWalshProduct.phase dot
  exact Fintype.sum_prod_type ..

/-- The actual gauge table swaps the full halves and records the
corresponding pairing phase, in every allocated column. -/
theorem physical_table (H f : ℕ) (x : Address (Half H f)) :
    (table H f).look (location H f x) (0,0) = (location H f (swap x),(phase x).val) := by
  induction f with
  | zero =>
    rw [location_columns,location_columns,phase_columns]
    simp
    rfl
  | succ f ih =>
    conv_lhs => rw [location_succ]
    have hLo : location H f (lowPart x) < (table H f).len := by
      rw [MiddleGaugeTableRAM.table_len]
      exact (bits (2*H*f)).bd _
    rw [MiddleGaugeTableRAM.lifted_digit H f _ _ (digit_bound x _) hLo,
        digit_exact, ih, location_succ, phase_columns H (f+1) x,Fin.sum_univ_castSucc, ZMod.val_add]
    have hLoSwap : lowPart (swap x) = swap (lowPart x) := by funext i; cases i <;> rfl
    rw [hLoSwap, phase_columns]
    congr 1
    rw [Nat.add_comm]
    rfl

theorem dot_reaxis (H f : ℕ) (x y : Address (Half H f)) :
    dot (reaxis H f x) (reaxis H f y) = dot x y :=
  (axis H f).symm.sum_comp (fun i => x i * y i)

abbrev Tagged (m a f : ℕ) := PairedWalshProduct.PackedHalf m a f

def untag (m a f : ℕ) : Tagged m a f ≃ Half (m+a) f :=
  Equiv.prodCongr (Equiv.refl _) finSumFinEquiv

def tagAddress (m a f : ℕ) : Address (Tagged m a f) ≃ Address (Half (m+a) f) :=
  (Equiv.sumCongr (untag m a f) (untag m a f)).arrowCongr (Equiv.refl F)

def axes (m a f : ℕ) : Address (Tagged m a f) ≃ Bits (2*(m+a)*f) :=
  (tagAddress m a f).trans (reaxis (m+a) f)

def address (m a f : ℕ) : Address (Tagged m a f) ≃ Fin (2^(2*(m+a)*f)) :=
  (axes m a f).trans (bits (2*(m+a)*f)).index

theorem tagged_phase {m a f : ℕ} (x : Address (Tagged m a f)) :
    phase (tagAddress m a f x) = phase x := by
  unfold PairedWalshProduct.phase dot
  exact (untag m a f).symm.sum_comp (fun i => left x i * right x i)

theorem tagged_swap {m a f : ℕ} (x : Address (Tagged m a f)) :
    tagAddress m a f (swap x) = swap (tagAddress m a f x) := by
  funext i
  cases i <;> rfl

theorem axes_dot {m a f : ℕ} (x y : Address (Tagged m a f)) :
    dot (axes m a f x) (axes m a f y) = dot x y := by
  change dot (reaxis (m+a) f (tagAddress m a f x)) (reaxis (m+a) f (tagAddress m a f y)) = _
  rw [dot_reaxis]
  exact (Equiv.sumCongr (untag m a f) (untag m a f)).symm.sum_comp (fun i => x i*y i)

theorem tagged_table {m a f : ℕ} (x : Address (Tagged m a f)) :
    (table (m+a) f).look (address m a f x).val (0,0) =
      ((address m a f (swap x)).val,(phase x).val) := by
  change (table (m+a) f).look (location (m+a) f (tagAddress m a f x)) (0,0) =
    (location (m+a) f (tagAddress m a f (swap x)),(phase x).val)
  rw [physical_table,tagged_phase,tagged_swap]

def operator {A : Type*} [Fintype A] [DecidableEq A] {V : ℕ} (e : A ≃ Fin V) :
    Matrix A A ℂ →+* PackedMiddleSemantics.Query V :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin V) (Fin V) ℂ ≃ₐ[ℂ]
    Module.End ℂ (PackedMiddleSemantics.Row V)).toRingHom.comp (Matrix.reindexRingEquiv ℂ e).toRingHom

theorem operator_at {A : Type*} [Fintype A] [DecidableEq A] {V : ℕ} (e : A ≃ Fin V)
    (M : Matrix A A ℂ) (v : PackedMiddleSemantics.Row V) (x : A) :
    ((operator e M) • v) (e x) = (M *ᵥ (v ∘ e)) x := by
  change (((Matrix.reindex e e M).mulVec v) (e x)) = _
  unfold Matrix.mulVec dotProduct
  rw [← e.sum_comp]
  apply sum_congr rfl
  intro i _
  simp [Matrix.reindex_apply]

def physicalQuery {t m : ℕ} (a f : ℕ) (hm : 2*t=m+1) (j : Fin (2*t)) :
    PackedMiddleSemantics.Query (2^(2*(m+a)*f)) :=
  operator (address m a f) (PairedWalshProduct.query (PairedWalshProduct.augmentedTest (j.cast hm)))

/-- The padding query only moves a row between grades. -/
theorem physical_identity {t m : ℕ} (a f : ℕ) (hm : 2*t=m+1) :
    physicalQuery a f hm ((Fin.last m).cast hm.symm) = 1 := by
  simp only [physicalQuery,Fin.cast_cast,Fin.cast_eq_self,PairedWalshProduct.augmentedTest,
    Fin.lastCases_last,PairedWalshProduct.query_zero,map_one]

/-- Real packed queries are the normalized active chirp kernel with the
unchanged spectator coordinates, in the scheduler's address order. -/
theorem physical_real {t m : ℕ} (a f : ℕ) (hm : 2*t=m+1) (j : Fin m)
    (r : PackedMiddleSemantics.Row (2^(2*(m+a)*f))) (y : Address (Tagged m a f)) :
    (physicalQuery a f hm (j.castSucc.cast hm.symm) • r) (address m a f y) =
      ∑ x : Address (Tagged m a f),
        let u := (PairedWalshProduct.selectPaired j y).1
        let v := (PairedWalshProduct.selectPaired j x).1
        (sign (dot (left u+left v) (right u+right v))/(2:ℂ)^((a+1)*f) *
          (if (PairedWalshProduct.selectPaired j y).2=(PairedWalshProduct.selectPaired j x).2 then 1 else 0)) *
          r (address m a f x) := by
  simp only [physicalQuery,Fin.cast_cast,Fin.cast_eq_self,PairedWalshProduct.augmentedTest,
    Fin.lastCases_castSucc]
  rw [operator_at]
  unfold Matrix.mulVec dotProduct
  simp only [Function.comp_apply,PairedWalshProduct.real_query_kernel]

theorem physical_comm {t m : ℕ} (a f : ℕ) (hm : 2*t=m+1) (j k : Fin (2*t)) :
    Commute (physicalQuery a f hm j) (physicalQuery a f hm k) := by
  unfold physicalQuery Commute SemiconjBy
  rw [←map_mul,←map_mul,(PairedWalshProduct.query_comm _ _).eq]

theorem physical_invol {t m : ℕ} (a f : ℕ) (hm : 2*t=m+1) (j : Fin (2*t)) :
    physicalQuery a f hm j * physicalQuery a f hm j = 1 := by
  unfold physicalQuery
  rw [←map_mul,PairedWalshProduct.query_sq,map_one]

theorem physical_word {t m : ℕ} (a f : ℕ) (hm : 2*t=m+1) (odd : Odd m) :
    MiddleLayer.word (physicalQuery a f hm) (physical_comm a f hm) univ =
      operator (address m a f) (PairedWalshProduct.query phase) := by
  let test (j : Fin (2*t)) := @PairedWalshProduct.augmentedTest m a f (j.cast hm)
  let Q := PairedWalshProduct.query ∘ test
  let op := operator (address m a f)
  let hc (i j : Fin (2*t)) : Commute (Q i) (Q j) := PairedWalshProduct.query_comm _ _
  have he : MiddleLayer.word (physicalQuery a f hm) (physical_comm a f hm) univ =
      op (MiddleLayer.word Q hc univ) :=
    (Finset.map_noncommProd univ Q _ op).symm
  rw [he,PairedWalshProduct.query_word]
  have htest : ∑ j, test j = phase :=
    ((finCongr hm).sum_comp (@PairedWalshProduct.augmentedTest m a f)).trans
      (PairedWalshProduct.test_sum odd)
  rw [htest]

/-- The physical packed swap and signs recover the unnormalized Walsh
row from the normalized product of the real queries and the identity. -/
theorem physical_recover {t m : ℕ} (a f : ℕ) (hm : 2*t=m+1) (odd : Odd m)
    (r : PackedMiddleSemantics.Row (2^(2*(m+a)*f)))
    (x : Address (Tagged m a f)) :
    let G := table (m+a) f
    let j := address m a f x
    let s := address m a f (swap x)
    let V := fun i => PackedMiddleSemantics.signAt G i.val * r i
    (2:ℂ)^((m+a)*f) * (PackedMiddleSemantics.signAt G j.val *
      (MiddleLayer.word (physicalQuery a f hm) (physical_comm a f hm) univ • V) s) =
      (wal (Fin (2*(m+a)*f)) *ᵥ (fun y => r ((bits (2*(m+a)*f)).toIx y))) (axes m a f x) := by
  classical
  intro G j s V
  have hSign (y : Address (Tagged m a f)) :
      PackedMiddleSemantics.signAt G (address m a f y).val = sign (phase y) := by
    change PackedMiddleSemantics.signAt (table (m+a) f) (address m a f y).val = sign (phase y)
    unfold PackedMiddleSemantics.signAt sign
    simp only [tagged_table,ZMod.val_eq_zero]
  have hcard : Fintype.card (Tagged m a f) = (m+a)*f := by
    simp [Tagged,PairedWalshProduct.PackedHalf,Nat.mul_comm]
  rw [physical_word a f hm odd, hSign]
  change (2:ℂ)^((m+a)*f)*(sign (phase x) *
    ((operator (address m a f) (PairedWalshProduct.query phase)) • V) (address m a f (swap x))) = _
  rw [operator_at]
  have hV : V ∘ address m a f = fun y => sign (phase y) * r (address m a f y) := by
    funext y
    change PackedMiddleSemantics.signAt G (address m a f y).val * r _ = _
    rw [hSign]
  rw [hV, ←hcard,PairedWalshProduct.recover]
  unfold Matrix.mulVec dotProduct
  rw [← (axes m a f).sum_comp]
  apply sum_congr rfl
  intro y _
  change wal (Tagged m a f ⊕ Tagged m a f) x y * r (address m a f y) =
    wal (Fin (2*(m+a)*f)) (axes m a f x) (axes m a f y) * r ((bits (2*(m+a)*f)).toIx (axes m a f y))
  rw [wal_apply, wal_apply, axes_dot]
  rfl

end
end AdaptiveDFT.PackedWalshGauge


