-- Prove2me | Definitions.hex_28.hex_a1.Def_NCEntropy11
-- name    : NCEntropy11
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:31:26.711795+00:00
-- url     : https://prove2.me/theorems/28a100bd-ab7f-5e84-9160-56c5df136036
-- title:
--   Rational mask channels and their entropy profiles
-- statement:
--   A rational distribution over masks and a computable survival test determine the Choi matrix of the publicly flagged channel. The first ordinary mask and the switched second mask are constructed this way. Their product actions give entropy profiles for the receiver and the complementary output at all positive blocklengths.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.SwitchIndex, Noncomputability.SwitchFlags, Noncomputability.WeightedFilter, Noncomputability.SwitchProgram.

import Definitions.hex_1d.hex_20.Def_NCEntropy10

/- Noncomputability.SwitchIndex -/
section
/-! # Effective numbering and exact probabilities of the switched mask

The low digit is the ordinary flag. The high digit specifies whether
to switch and which of the three replacements to use. Both digits
are public, even when one of the random choices goes unused.
-/

noncomputable section
namespace Noncomputability.Layout
open Graph Primrec
open scoped Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 8192

abbrev Switches (b : ℕ) := Mask.SwitchFlag (widths b)

private abbrev Digit := Bool × Fin 3
private def number := Fintype.equivFin Digit

def switchIndex (b : ℕ) (E : Flags b ≃ Index b) :
    Switches b ≃ Fin (Fintype.card (Switches b)) :=
  ((number.prodCongr E).trans finProdFinEquiv).trans (finCongr
    (Fintype.card_prod Digit (Flags b)).symm)

def switchDigit (b j : ℕ) : Bool × Fin 3 :=
  number.symm (Fin.ofNat _ (j / Fintype.card (Flags b)))

theorem switchDigit_index (b : ℕ) (E : Flags b ≃ Index b) (u : Switches b) :
    switchDigit b (switchIndex b E u).val = u.1 := by
  have hi : (switchIndex b E u).val / Fintype.card (Flags b) = (number u.1).val :=
    congrArg (fun z => z.1.val) (finProdFinEquiv.symm_apply_apply (number u.1,E u.2))
  rw [switchDigit, hi]
  simp [Fin.ofNat_eq_cast]

theorem switchIndex_mod (b : ℕ) (E : Flags b ≃ Index b) (u : Switches b) :
    (switchIndex b E u).val % Fintype.card (Flags b) = (E u.2).val :=
  congrArg (fun z => z.2.val) (finProdFinEquiv.symm_apply_apply (number u.1,E u.2))

variable {α : Type} [Primcodable α] {b j : α → ℕ}

theorem switch_count_rec (hb : Primrec b) :
    Primrec fun a => Fintype.card (Switches (b a)) :=
  (nat_mul.comp (const (Fintype.card Digit)) (flag_index.1.comp hb)).of_eq
    fun a => (Fintype.card_prod Digit (Flags (b a))).symm

theorem switchDigit_rec (hb : Primrec b) (hj : Primrec j) {P : α → Bool × Fin 3 → Prop}
    (hP : ∀ c, PrimrecPred fun a => P a c) :
    PrimrecPred fun a => P a (switchDigit (b a) (j a)) := by
  have hd : Primrec fun a => (number (switchDigit (b a) (j a))).val := by
    refine (nat_mod.comp (nat_div.comp hj (flag_index.1.comp hb))
      (const (Fintype.card Digit))).of_eq fun a => ?_
    simp only [switchDigit, Equiv.apply_symm_apply, Fin.val_ofNat]
  have all : PrimrecPred fun a => ∀ c, switchDigit (b a) (j a) = c → P a c := by
    apply finite_all
    intro c
    refine imp_rec ((Primrec.eq.comp hd (const (number c).val)).of_eq fun a => ?_) (hP c)
    rw [Fin.val_inj, Equiv.apply_eq_iff_eq]
  exact all.of_eq fun _ => by simp

private def numerator (q : Fraction) (c : Bool) : Fraction :=
  if c then q else Fraction.plus (1,0,0) q.flip

private theorem numerator_val (q : Fraction) (c : Bool) :
    (numerator q c).val = if c then q.val else 1 - q.val := by
  cases c
  · simp [numerator, Fraction.val_plus, Fraction.val_flip,
      show Fraction.val (1,0,0) = 1 by norm_num [Fraction.val_eq], sub_eq_add_neg]
  · rfl

private theorem val_over (q : Fraction) (n : ℕ) (hn : 0 < n) :
    (q.over n).val = q.val / (n : ℝ) := by
  simp only [Fraction.val, Fraction.rat_over q n hn, Rat.cast_div, Rat.cast_natCast]

theorem switch_weights (hb : Primrec b) (p : α → Fraction) (hp : Primrec p)
    (E : ∀ k, Flags k ≃ Index k) :
    ∃ r : α × ℕ → Fraction, Primrec r ∧
      ∀ t (u : Switches (b t)), ((r (t,(switchIndex (b t) (E (b t)) u).val)).rat : ℝ) =
        Mask.switchWeight (widths (b t)) (p t).val u := by
  have bit : PrimrecPred fun z : α × ℕ => (switchDigit (b z.1) z.2).1 = true := by
    apply switchDigit_rec (P := fun _ c => c.1 = true) (hb.comp fst) snd
    exact fun c => ⟨fun _ => inferInstance, const (decide (c.1 = true))⟩
  have num : Primrec fun z : α × ℕ => numerator (p z.1) (switchDigit (b z.1) z.2).1 :=
    Primrec.ite bit (hp.comp fst)
      (Fraction.plus_rec.comp (const (1,0,0)) (Fraction.flip_rec.comp (hp.comp fst)))
  refine ⟨_, Fraction.over_rec.comp (Fraction.over_rec.comp num (const 3))
    (flag_index.1.comp (hb.comp fst)), ?_⟩
  intro t u
  let v := numerator (p t) (switchDigit (b t) (switchIndex (b t) (E (b t)) u).val).1
  change ((v.over 3).over (Fintype.card (Flags (b t)))).val = _
  have pos := Fintype.card_pos_iff.mpr (halfLaw (b t)).nonempty
  rw [val_over _ _ pos, val_over _ _ (by decide)]
  unfold v
  rw [switchDigit_index, numerator_val, Mask.switchWeight, Mask.weight, one_div, div_eq_mul_inv]
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num]

end Noncomputability.Layout
end
end

/- Noncomputability.SwitchFlags -/
section
/-! # Realizing and testing the three switch masks -/

namespace Noncomputability.Graph
open Mask Sharing Layout Primrec Finset
open scoped Classical

/-- Each switch subspace occurs as the retained space of a genuine
flag, since all half-dimensional spaces have equally many flags. -/
theorem switch_flags (b : ℕ) :
    ∃ R : Fin 3 → Mask.Flag (widths b), ∀ t i, Mask.retained (R t i) = switch b t i := by
  have one (t : Fin 3) (i : Site) : ∃ g : Mask.Change (widths b i), retained g = switch b t i := by
    let u : Mask.Change (widths b i) := LinearEquiv.refl _ _
    have pos : 0 < #{g : Mask.Change (widths b i) | retained g = switch b t i} := by
      rw [uniform_retained _ (retained u) (switch_finrank b t i) (finrank_retained u)]
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨g,hg⟩ := card_pos.mp pos
    exact ⟨g,(mem_filter.mp hg).2⟩
  choose R hR using one
  exact ⟨R,hR⟩

variable {α : Type} [Primcodable α] {b : α → ℕ}

private theorem control_rec (hb : Primrec b) (t : Fin 3) {x : ∀ a, V (b a)} (hx : WRec x) :
    WRec (fun a => (switchControl (b a) t (x a)).1) ∧
    WRec (fun a => (switchControl (b a) t (x a)).2) := by
  have hl := hx.left (s := b) hb
  have hr := hx.right (s := b) hb
  have hz := wzero (r := b)
  rcases (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) t with rfl | rfl | rfl
  · exact ⟨hx,wzero⟩
  · exact ⟨hl.concat hz hb,hz.concat hr hb⟩
  · exact ⟨hz.concat hl hb,hz.concat hr hb⟩

set_option maxHeartbeats 1000000 in
private theorem switchMap_rec (hb : Primrec b) (t : Fin 3) (i : Site)
    {x : ∀ a, Word (widths (b a) i)} (hx : WRec x) :
    WRec (fun a => (switchMap (b a) t i (x a)).1) ∧
    WRec (fun a => (switchMap (b a) t i (x a)).2) := by
  rcases i with j|u
  · by_cases h : j = .inl 0
    · subst j
      exact control_rec hb t hx
    have ordinary (a : α) : switchMap (b a) t (.inl j) = switchOrdinary (b a + b a) t := by
      unfold switchMap
      exact if_neg h
    simp only [ordinary]
    rcases (by decide : ∀ t : Fin 3, t = 0 ∨ t = 1 ∨ t = 2) t with rfl | rfl | rfl
    · exact ⟨hx,wzero⟩
    · exact ⟨wzero,hx⟩
    · exact ⟨hx,hx⟩
  · exact ⟨hx,wzero⟩

/-- Test membership in each switch image directly, without needing
to compute a particular extension of the switch to a full flag. -/
theorem switch_test_rec {z : ∀ a, Survival.Label (total (b a)) 1}
    (hb : Primrec b) (hz : FlagTables.LRec z) (t : Fin 3) :
    PrimrecPred fun a => ∀ i, ((Layout.labels (b a)).symm (z a) i) ∈ switch (b a) t i := by
  apply finite_all
  intro i
  have width_rec : Primrec fun a => widths (b a) i := by
    rcases i with j|u
    · exact nat_add.comp hb hb
    · exact hb
  obtain ⟨p,q⟩ := Layout.block_rec hb hz i
  have test : PrimrecPred fun a => ∀ x,
      switchMap (b a) t i x ≠ (Layout.labels (b a)).symm (z a) i := by
    apply word_all_rec width_rec
    intro β _ f hf x hx
    obtain ⟨u,v⟩ := switchMap_rec (hb.comp hf) t i hx
    exact (((u.eq (p.comp hf)).and (v.eq (q.comp hf))).of_eq
      (fun _ => Prod.ext_iff.symm)).not
  exact test.not.of_eq fun a => by
    simp only [switch, LinearMap.mem_range, not_forall, not_not]

end Noncomputability.Graph
end

/- Noncomputability.WeightedFilter -/
section
/-! # Compiling Pauli filters with a variable rational flag law

The output flag selects both the survival test and its rational probability.
No ordering of the Kraus indices is needed to compute the Choi table.
-/

namespace Noncomputability.Mask
open Nonadditivity Channels Sharing RealPauli FlagTables Primrec

variable {α : Type} [Primcodable α]

/-- Use the high output digits for the flags. Only equal digits contribute,
with the corresponding branch response scaled by the exact probability. -/
private theorem weighted_table {d : α → ℕ} (hd : Primrec d) (k : α → ℕ)
    (r : α × ℕ → Fraction) (hr : Primrec r)
    (q : (α × ℕ) × ℕ × ℕ × ℕ × ℕ → Fraction) (hq : Primrec q) :
    ∃ Q : α × ℕ × ℕ × ℕ × ℕ → Fraction, Primrec Q ∧
      ∀ t (i j : Fin (d t)) (x y : Fin (k t * d t)),
      ((Q (t,i.val,x.val,j.val,y.val)).rat : ℂ) =
        if x.divNat = y.divNat then
          ((r (t,x.divNat.val)).rat : ℂ) *
            ((q ((t,x.divNat.val),i.val,j.val,x.modNat.val,y.modNat.val)).rat : ℂ)
        else 0 := by
  let Args := α × ℕ × ℕ × ℕ × ℕ
  have ht : Primrec (fun z : Args => z.1) := fst
  have hx : Primrec (fun z : Args => z.2.2.1) := fst.comp (snd.comp snd)
  have hjy : Primrec (fun z : Args => z.2.2.2) := snd.comp (snd.comp snd)
  have hy := snd.comp hjy
  have size := hd.comp ht
  have flag := nat_div.comp hx size
  have branch := ht.pair flag
  have code := hq.comp (branch.pair ((fst.comp snd).pair ((fst.comp hjy).pair
    ((nat_mod.comp hx size).pair (nat_mod.comp hy size)))))
  refine ⟨_, Primrec.ite (Primrec.eq.comp flag (nat_div.comp hy size))
    (Fraction.times_rec.comp (hr.comp branch) code) (const (0,0,0)), ?_⟩
  intro t i j x y
  let v := q ((t,x.divNat.val),i.val,j.val,x.modNat.val,y.modNat.val)
  change (((if x.divNat.val = y.divNat.val then (r (t,x.divNat.val)).times v
    else (0,0,0) : Fraction).rat : ℂ)) = _
  simp only [Fin.val_inj]
  split
  · rw [Fraction.rat_times, Rat.cast_mul]
  · simp [Fraction.rat]

/-- A single program handles all input dimensions and flag alphabets,
including flags of probability zero. -/
theorem compile_weighted {F : α → Type} [∀ t, Fintype (F t)] [∀ t, DecidableEq (F t)]
    {K : α → Type} [∀ t, Fintype (K t)] {b m : α → ℕ} (hb : Primrec b) (hm : Primrec m)
    (hcard : Primrec (fun t => Fintype.card (F t)))
    (E : ∀ t, F t ≃ Fin (Fintype.card (F t))) (p : ∀ t, FlagLaw (F t))
    (r : α × ℕ → Fraction) (hr : Primrec r)
    (rat : ∀ t i, ((r (t,(E t i).val)).rat : ℝ) = (p t).weight i)
    (T : ∀ t, F t → KrausChannel (Survival.Rows (b t) (m t)) (Survival.Rows (b t) (m t)) (K t))
    (keep : ∀ t, ℕ → Survival.Label (b t) (m t) → Bool)
    (hk : ∀ (β : Type) [Primcodable β] (f : β → α) (i : β → ℕ), Primrec f → Primrec i →
      ∀ x : ∀ z, Survival.Label (b (f z)) (m (f z)), LRec x →
        PrimrecPred fun z => keep (f z) (i z) (x z) = true)
    (act : ∀ t i z, (T t i).adjointMap (W z) = if keep t (E t i).val z then W z else 0) :
    ∃ s : α → MatrixCode, Primrec s ∧ ∀ t, Encodes (s t) (indexedFlag (E t) (p t) (T t)) := by
  have fst' : Primrec (fun z : α × ℕ => z.1) := fst
  obtain ⟨q,hq,eq⟩ := filter_program (hb.comp fst') (hm.comp fst')
    (fun z => keep z.1 z.2) (fun β _ f hf => hk β _ _ (fst.comp hf) (snd.comp hf))
  have hd := dimension_rec hb hm
  obtain ⟨Q,hQ,Qeq⟩ := weighted_table hd (fun t => Fintype.card (F t)) r hr q hq
  let arr (t : α) (i x j y : ℕ) := Q (t,i,x,j,y)
  refine ⟨fun t => MatrixCode.pack (2^(b t*m t)) (Fintype.card (F t) * 2^(b t*m t)) (arr t),
    MatrixCode.pack_rec (f := arr) hd (nat_mul.comp hcard hd) ?_, ?_⟩
  · exact hQ.comp ((fst.comp (fst.comp (fst.comp fst))).pair
      ((snd.comp (fst.comp (fst.comp fst))).pair
        ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))))
  · intro t
    refine ⟨fun i x j y => Q (t,i.val,x.val,j.val,y.val), MatrixCode.pack_eq _ _ (arr t), ?_⟩
    intro i x j y
    erw [indexed_flag_choi, Qeq]
    split
    · let e := Binary.rowsEquiv (b t) (m t)
      have h := eq (t,x.divNat.val) (e.symm i) (e.symm j) (e.symm x.modNat) (e.symm y.modNat)
      erw [e.apply_symm_apply i, e.apply_symm_apply j,
        e.apply_symm_apply x.modNat, e.apply_symm_apply y.modNat] at h
      rw [← rat, Complex.ofReal_ratCast, filter_single _ _ (act t ((E t).symm x.divNat)),
        Equiv.apply_symm_apply, h]
    · rfl

end Noncomputability.Mask
end

/- Noncomputability.SwitchProgram -/
section
/-! # Exact Choi programs for the switched second mask

The ordinary test reads a general linear map at each site. The replacement
test uses the specified subspaces directly, so the uniform program is
independent of the flag representatives chosen for the three switches.
-/

noncomputable section
namespace Noncomputability.Layout
open Nonadditivity Channels Graph Primrec
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

private def switchTest (u : Site → ℕ × ℕ → ℕ) (b j : ℕ)
    (z : Survival.Label (total b) 1) : Bool :=
  if (switchDigit b j).1 then
    decide (∀ i, (labels b).symm z i ∈ switch b (switchDigit b j).2 i)
  else halfTest u b (j % Fintype.card (Flags b)) z

private theorem switchTest_rec {u : Site → ℕ × ℕ → ℕ} (hu : ∀ i, Primrec (u i))
    {α : Type} [Primcodable α] {b j : α → ℕ} {z : ∀ a, Survival.Label (total (b a)) 1}
    (hb : Primrec b) (hj : Primrec j) (hz : FlagTables.LRec z) :
    PrimrecPred fun a => switchTest u (b a) (j a) (z a) = true := by
  apply switchDigit_rec (P := fun a c =>
    (if c.1 then decide (∀ i, (labels (b a)).symm (z a) i ∈ switch (b a) c.2 i)
     else halfTest u (b a) (j a % Fintype.card (Flags (b a))) (z a)) = true) hb hj
  rintro ⟨(_|_),t⟩
  · exact halfTest_rec hu hb (nat_mod.comp hj (flag_index.1.comp hb)) hz
  · exact (Graph.switch_test_rec hb hz t).of_eq fun _ => by simp only [if_true, decide_eq_true_eq]

private theorem switchTest_index (u : Site → ℕ × ℕ → ℕ)
    (b : ℕ) (E : Flags b ≃ Index b) (he : ∀ g : Flags b, readFlag u b (E g).val = g)
    (R : Fin 3 → Flags b) (hR : ∀ t i, Mask.retained (R t i) = switch b t i)
    (v : Switches b) (z : Survival.Label (total b) 1) :
    switchTest u b (switchIndex b E v).val z =
      Mask.keep (widths b) (Mask.choice (widths b) R v) ((labels b).symm z) := by
  rw [switchTest, switchDigit_index, switchIndex_mod, halfTest, he, Mask.choice]
  by_cases hv : v.1.1 = true
  · rw [if_pos hv, if_pos hv]
    apply Bool.eq_iff_iff.mpr
    simp only [Mask.keep, decide_eq_true_eq, ← Mask.mem_retained, hR]
  · rw [if_neg hv, if_neg hv]

theorem switch_program {α : Type} [Primcodable α] {b : α → ℕ} (hb : Primrec b)
    (p : α → Fraction) (hp : Primrec p)
    (q : ∀ t, Sharing.FlagLaw (Mask.SwitchFlag (Graph.widths (b t))))
    (hq : ∀ t u, (q t).weight u = Mask.switchWeight (Graph.widths (b t)) (p t).val u)
    (R : ∀ b, Fin 3 → Flags b)
    (hR : ∀ b t i, Mask.retained (R b t i) = Graph.switch b t i)
    (U : ∀ b, Env b → unitary (RealPauli.Register (Graph.total b) 1))
    (act : ∀ b, Mask.ActsBySigns (Graph.widths b) (labels b) (U b)) :
    ∃ s : α → MatrixCode, Primrec s ∧ ∀ t,
      ∃ (E : Mask.SwitchFlag (Graph.widths (b t)) ≃
          Fin (Fintype.card (Mask.SwitchFlag (Graph.widths (b t)))))
        (T : Mask.SwitchFlag (Graph.widths (b t)) → Branch (b t)),
        (∀ u X, (T u).map X = (KrausChannel.uniformUnitary
          (fun a : Mask.erase (Graph.widths (b t))
            (Mask.choice (Graph.widths (b t)) (R (b t)) u) => U (b t) a.val)).map X) ∧
        Noncomputability.Encodes (s t) (Mask.indexedFlag E (q t) T) := by
  obtain ⟨_,E,u,hu,he⟩ := flag_index
  obtain ⟨r,hr,mass⟩ := switch_weights hb p hp E
  choose T eq ha using fun k => half_branches k (U k) (act k)
  let index (t : α) := switchIndex (b t) (E (b t))
  let N (t : α) (v : Switches (b t)) :=
    T (b t) (Mask.choice (widths (b t)) (R (b t)) v)
  have test (t : α) (v : Switches (b t)) (z) : (N t v).adjointMap (RealPauli.W z) =
      if switchTest u (b t) (index t v).val z then RealPauli.W z else 0 := by
    unfold index N
    rw [ha, switchTest_index u (b t) (E (b t)) (he _) (R (b t)) (hR _)]
  obtain ⟨s,hs,enc⟩ := Mask.compile_weighted (total_rec hb) (const 1) (switch_count_rec hb)
    index q r hr (fun t v => (mass t v).trans (hq t v).symm) N
    (fun t => switchTest u (b t))
    (fun _ _ _ _ hf hi _ hx => switchTest_rec hu (hb.comp hf) hi hx) test
  exact ⟨s,hs,fun t => ⟨index t,N t,fun _ => eq (b t) _,enc t⟩⟩

end Noncomputability.Layout
end
end

/- Noncomputability.NumberedFilter -/
section
/-! # Choi entries of the numbered public channel -/

namespace Noncomputability.Mask
open Nonadditivity Channels Sharing

/-- A pair of different flag digits gives zero. For equal digits the entry
is the branch probability times its matrix-unit response. -/
theorem numbered_flag_choi {F K : Type} [Fintype F] [DecidableEq F] [Fintype K] {b m : ℕ}
    (p : FlagLaw F) (T : F → KrausChannel (Survival.Rows b m) (Survival.Rows b m) K)
    (i j : Fin (2^(b*m))) (x y : Fin (Fintype.card F * 2^(b*m))) :
    (numberedFlag p T).choi (i,x) (j,y) =
      if x.divNat = y.divNat then
        (p.weight ((Fintype.equivFin F).symm x.divNat) : ℂ) *
        (T ((Fintype.equivFin F).symm x.divNat)).map
          (Matrix.single ((Binary.rowsEquiv b m).symm i) ((Binary.rowsEquiv b m).symm j) 1)
          ((Binary.rowsEquiv b m).symm x.modNat) ((Binary.rowsEquiv b m).symm y.modNat)
      else 0 := by
  let r := Binary.rowsEquiv b m
  let f := Fintype.equivFin F
  let e := (f.prodCongr r).trans finProdFinEquiv
  have unit : Matrix.single i j (1 : ℂ) =
      Matrix.reindex r r (Matrix.single (r.symm i) (r.symm j) 1) := by
    ext a c : 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.single_apply,
      r.symm.injective.eq_iff]
  change (((flagged p T).reindex r e).reindexKraus (Fintype.equivFin _)).map
    (Matrix.single i j 1) x y = _
  rw [KrausChannel.reindexKraus_map, unit, KrausChannel.reindex_map]
  change (flagged p T).map (Matrix.single (r.symm i) (r.symm j) 1)
    (f.symm x.divNat, r.symm x.modNat) (f.symm y.divNat, r.symm y.modNat) = _
  rw [flagged_entry]
  by_cases h : x.divNat = y.divNat
  · rw [if_pos (congrArg f.symm h), if_pos h]
  · rw [if_neg (f.symm.injective.ne h), if_neg h]

end Noncomputability.Mask
end

/- Noncomputability.FlagTablePack -/
section
/-! # Compiling a fixed finite family of publicly flagged channels -/
namespace Noncomputability.Mask
open Sharing Primrec

/-- A fixed finite family of programs can be selected by the numerical
index of its flag. The flag type itself needs no computable encoding. -/
private theorem select_flag {α F : Type} [Primcodable α] [Fintype F] [DecidableEq F]
    {x : α → ℕ} (hx : Primrec x) (g : F → α → Fraction) (hg : ∀ f, Primrec (g f)) :
    ∃ h : α → Fraction, Primrec h ∧ ∀ a (i : Fin (Fintype.card F)),
      x a = i.val → h a = g ((Fintype.equivFin F).symm i) a := by
  let e := Fintype.equivFin F
  have on (s : Finset F) : ∃ h : α → Fraction, Primrec h ∧
      ∀ a f, f ∈ s → x a = (e f).val → h a = g f a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, const (0,0,0), by simp⟩
    | @insert f s _ ih =>
      obtain ⟨h,hh,eq⟩ := ih
      refine ⟨_, Primrec.ite (Primrec.eq.comp hx (const (e f).val)) (hg f) hh, ?_⟩
      intro a k hk ha
      simp only [ha, Fin.val_inj, e.injective.eq_iff]
      split
      next hfk => rw [hfk]
      next hfk => exact eq a k (Finset.mem_of_mem_insert_of_ne hk hfk) ha
  obtain ⟨h,hh,eq⟩ := on Finset.univ
  refine ⟨h,hh,fun a i hi => eq a _ (Finset.mem_univ _) ?_⟩
  exact hi.trans (congrArg Fin.val (e.apply_symm_apply i)).symm

/-- Public flag blocks have the weighted branch entries on the diagonal
and zero entries between distinct flags. The compiled Choi table reads
indices in input, output, input, output order. -/
theorem pack_flags {α F : Type} [Primcodable α] [Fintype F] [DecidableEq F]
    {d : α → ℕ} (hd : Primrec d) (p : FlagLaw F)
    (rat : ∀ f, ∃ r : Fraction, (r.rat : ℝ) = p.weight f)
    (q : F → α × ℕ × ℕ × ℕ × ℕ → Fraction) (hq : ∀ f, Primrec (q f)) :
    ∃ Q : α × ℕ × ℕ × ℕ × ℕ → Fraction, Primrec Q ∧
      ∀ t (i j : Fin (d t)) (x y : Fin (Fintype.card F * d t)),
      let f := (Fintype.equivFin F).symm x.divNat
      ((Q (t,i.val,x.val,j.val,y.val)).rat : ℂ) =
        if x.divNat = y.divNat then
          (p.weight f : ℂ) * ((q f (t,i.val,j.val,x.modNat.val,y.modNat.val)).rat : ℂ)
        else 0 := by
  choose w hw using rat
  let Args := α × ℕ × ℕ × ℕ × ℕ
  let indices (s : Args) : Args :=
    (s.1, s.2.1, s.2.2.2.1, s.2.2.1 % d s.1, s.2.2.2.2 % d s.1)
  have ht : Primrec (fun s : Args => s.1) := fst
  have hrest : Primrec (fun s : Args => s.2.2.2) := snd.comp (snd.comp snd)
  have hx : Primrec (fun s : Args => s.2.2.1) := fst.comp (snd.comp snd)
  have hy := snd.comp hrest
  have hd' := hd.comp ht
  have hi : Primrec indices :=
    ht.pair ((fst.comp snd).pair ((fst.comp hrest).pair
      ((nat_mod.comp hx hd').pair (nat_mod.comp hy hd'))))
  obtain ⟨g,hg,eq⟩ := select_flag (nat_div.comp hx hd')
    (fun f s => (w f).times (q f (indices s)))
    (fun f => Fraction.times_rec.comp (const _) ((hq f).comp hi))
  refine ⟨_, Primrec.ite (Primrec.eq.comp (nat_div.comp hx hd') (nat_div.comp hy hd'))
    hg (const (0,0,0)), ?_⟩
  intro t i j x y
  let z := (t,i.val,x.val,j.val,y.val)
  change (((if x.divNat.val = y.divNat.val then g z else (0,0,0) : Fraction).rat : ℂ)) = _
  simp only [Fin.val_inj, eq z x.divNat rfl]
  split
  · rw [Fraction.rat_times, Rat.cast_mul, ← hw, Complex.ofReal_ratCast]
    rfl
  · simp [Fraction.rat]

end Noncomputability.Mask
end

/- Noncomputability.FilterCompiler -/
section
/-! # From a Pauli survival test to a rational Choi matrix

The program uses the dimensions, the rational flag weights and the survival
predicate. It needs no code for the dilation or for the Kraus index type.
-/
namespace Noncomputability.Mask
open Nonadditivity Channels RealPauli Sharing FlagTables Primrec
set_option maxHeartbeats 900000

theorem compile_filter {α F : Type} [Primcodable α] [Fintype F] [DecidableEq F]
    {K : α → Type} [∀ t, Fintype (K t)] {b m : α → ℕ} (hb : Primrec b) (hm : Primrec m)
    (p : FlagLaw F) (rat : ∀ f, ∃ r : Fraction, (r.rat : ℝ) = p.weight f)
    (T : ∀ t, F → KrausChannel (Survival.Rows (b t) (m t)) (Survival.Rows (b t) (m t)) (K t))
    (keep : ∀ t, F → Survival.Label (b t) (m t) → Bool)
    (hk : ∀ i : F, ∀ (β : Type) [Primcodable β] (f : β → α), Primrec f →
      ∀ x : ∀ z, Survival.Label (b (f z)) (m (f z)), LRec x →
        PrimrecPred fun z => keep (f z) i (x z) = true)
    (act : ∀ t i z, (T t i).adjointMap (W z) = if keep t i z then W z else 0) :
    ∃ s : α → MatrixCode, Primrec s ∧ ∀ t, Encodes (s t) (numberedFlag p (T t)) := by
  choose q hq eq using fun i => filter_program hb hm (fun t => keep t i) (hk i)
  have hd := dimension_rec hb hm
  obtain ⟨Q,hQ,Qeq⟩ := pack_flags hd p rat q hq
  let arr (t : α) (i x j y : ℕ) := Q (t,i,x,j,y)
  refine ⟨fun t => MatrixCode.pack (2^(b t*m t)) (Fintype.card F * 2^(b t*m t)) (arr t),
    MatrixCode.pack_rec (f := arr) hd (nat_mul.comp (const _) hd) ?_, ?_⟩
  · exact hQ.comp ((fst.comp (fst.comp (fst.comp fst))).pair
      ((snd.comp (fst.comp (fst.comp fst))).pair
        ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd))))
  · intro t
    refine ⟨fun i x j y => Q (t,i.val,x.val,j.val,y.val), MatrixCode.pack_eq _ _ (arr t), ?_⟩
    intro i x j y
    erw [numbered_flag_choi p (T t) i j x y, Qeq]
    split
    · congr 1
      let e := Binary.rowsEquiv (b t) (m t)
      let f := (Fintype.equivFin F).symm x.divNat
      have h := eq f t (e.symm i) (e.symm j) (e.symm x.modNat) (e.symm y.modNat)
      erw [e.apply_symm_apply i, e.apply_symm_apply j,
        e.apply_symm_apply x.modNat, e.apply_symm_apply y.modNat] at h
      rw [filter_single _ _ (act t f), h]
    · rfl

end Noncomputability.Mask
end

/- Noncomputability.FirstMask -/
section
/-! A program for the fair first mask, including its public flag. -/
namespace Noncomputability.Layout
open Nonadditivity Channels Graph RandomPair Sharing
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1400000

/-- The same program works for any choice of the implementing unitaries.
This form lets the two ports share one displacement representation. -/
theorem first_program (U : ∀ b, Env b → unitary (RealPauli.Register (total b) 1))
    (act : ∀ b, Mask.ActsBySigns (widths b) (labels b) (U b)) :
    ∃ p : FlagLaw (Finset Site), (∀ S, p.weight S = (Fintype.card (Finset Site) : ℝ)⁻¹) ∧
    ∃ s : ℕ → MatrixCode, Primrec s ∧ ∀ b, ∃ T : Finset Site → Branch b,
      (∀ S X, (T S).map X = (KrausChannel.uniformUnitary
        (fun a : Mask.forget (widths b) S => U b a.val)).map X) ∧
      Noncomputability.Encodes (s b) (Mask.numberedFlag p T) := by
  let p : FlagLaw (Finset Site) :=
    { weight := fun _ => (Fintype.card (Finset Site) : ℝ)⁻¹
      nonneg := fun _ => by positivity
      sum_one := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (by positivity) }
  have rat (S) : ∃ r : Fraction, (r.rat : ℝ) = p.weight S := by
    obtain ⟨r,hr⟩ := Fraction.rat_surjective ((Fintype.card (Finset Site) : ℚ)⁻¹)
    exact ⟨r,by rw [hr, Rat.cast_inv, Rat.cast_natCast]⟩
  choose T eq ha using fun b => mask_branches b (U b) (act b)
  obtain ⟨s,hs,enc⟩ := Mask.compile_filter (total_rec Primrec.id) (Primrec.const 1) p rat
    T maskTest (fun i _ _ _ hf _ hx => maskTest_rec hf hx i) ha
  exact ⟨p,fun _ => rfl,s,hs,fun b => ⟨T b,eq b,enc b⟩⟩

theorem first_mask :
    ∃ p : FlagLaw (Finset Site), (∀ S, p.weight S = (Fintype.card (Finset Site) : ℝ)⁻¹) ∧
    ∃ (t : ℕ → ℕ) (s : ℕ → MatrixCode), Primrec t ∧ Primrec s ∧
    ∀ b, 8 ≤ b →
      ∃ (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
        (U : Mask.Dual (widths b) → unitary (RealPauli.Register (total b) 1))
        (T : Finset Site → KrausChannel (Survival.Rows (total b) 1)
          (Survival.Rows (total b) 1) (Mask.Dual (widths b))),
        Encodes b (t b) L w ∧ L 0 = LinearEquiv.refl _ _ ∧ Expander.Expands L ∧
        (∀ i, Mask.nullity (widths b) (physical L w) {i} = 0) ∧
        (∀ S, Mask.nullity (widths b) (physical L w) S < 162) ∧
        Mask.ActsBySigns (widths b) (physical L w) U ∧
        (∀ S X, (T S).map X = (KrausChannel.uniformUnitary
          (fun a : Mask.forget (widths b) S => U a.val)).map X) ∧
        Noncomputability.Encodes (s b) (Mask.numberedFlag p T) := by
  choose U act using fun b => Mask.displacements (widths b) (labels b)
  obtain ⟨p,hp,s,hs,h⟩ := first_program U act
  refine ⟨p,hp,chooseCode,s,chooseCode_rec,hs,fun b hb => ?_⟩
  obtain ⟨T,eq,enc⟩ := h b
  obtain ⟨code,first,expand,one,small⟩ := selected b hb
  exact ⟨L b,W b,U b,T,code,first,expand,one,small,act b,eq,enc⟩

end Noncomputability.Layout
end

/- Noncomputability.SwitchChannels -/
section
/-! # Uniform rational descriptions before activation -/
namespace Noncomputability.Layout
open Graph Sharing
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

theorem switch_channels {α : Type} [Primcodable α] {b : α → ℕ} (hb : Primrec b)
    (p : α → Fraction) (hp : Primrec p) (range : ∀ t, (p t).val ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (k : α → ℕ) (s₁ s₂ s₃ : α → MatrixCode),
      Primrec k ∧ Primrec s₁ ∧ Primrec s₂ ∧ Primrec s₃ ∧
      ∀ t, 8 ≤ b t → ∃ C : Ports (b t), C.Valid (p t).val ∧
        C.DescribedBy (k t) (s₁ t) (s₂ t) (s₃ t) := by
  choose U act using fun b => Mask.displacements (widths b) (labels b)
  choose R hR using Graph.switch_flags
  let q (t) : FlagLaw (Mask.SwitchFlag (widths (b t))) :=
    ⟨Mask.switchWeight _ (p t).val,
     Mask.switchWeight_nonneg _ _ (range t).1 (range t).2, Mask.switchWeight_sum _ _⟩
  obtain ⟨f,hf,s₁,h₁,first⟩ := first_program U act
  obtain ⟨E,s₂,h₂,second⟩ := second_program U act
  obtain ⟨s₃,h₃,third⟩ := switch_program hb p hp q (fun _ _ => rfl) R hR U act
  refine ⟨chooseCode ∘ b, s₁ ∘ b, s₂ ∘ b, s₃, chooseCode_rec.comp hb, h₁.comp hb,
    h₂.comp hb, h₃, fun t ht => ?_⟩
  obtain ⟨P,hP,codeP⟩ := first (b t)
  obtain ⟨Q,hQ,codeQ⟩ := second (b t)
  obtain ⟨E',T,hT,codeT⟩ := third t
  obtain ⟨code,id,expand,one,small⟩ := selected (b t) ht
  exact ⟨⟨L (b t),W (b t),U (b t),R (b t),P,Q,T,f,halfLaw (b t),q t,E (b t),E'⟩,
    ⟨id,expand,one,small,act (b t),hR (b t),hf,fun _ => rfl,fun _ => rfl,hP,hQ,hT⟩,
    code,codeP,codeQ,codeT⟩

end Noncomputability.Layout
end

/- Noncomputability.ReferenceOutput -/
section
/-! # Direct and complementary outputs of a local twirl

The same purification serves every subgroup and every Kraus realization.
All entropies of QIT states are in bits. The output entropies of Kraus
channels are converted from nats.
-/

namespace Noncomputability.ReferencePurity
open Nonadditivity Channels Entropy FlagEntropy Finset
open scoped Classical Matrix

variable {B G K : Type} [Fintype B] [DecidableEq B] [AddCommGroup G] [Fintype G]
  [Fintype K] [DecidableEq K]

private theorem state_bits (σ : DensityMatrix B) :
    (toState σ).vonNeumann = σ.vonNeumann / Real.log 2 :=
  (eq_div_iff (Real.log_pos one_lt_two).ne').mpr (toState_entropy σ)

section Local
variable {E : Type} [Fintype E] [DecidableEq E]
    (U : G → unitary (Matrix B B ℂ)) (H : AddSubgroup G) (T : KrausChannel B B K)
    (hT : ∀ X, T.map X = (KrausChannel.uniformUnitary (fun a : H => U a.val)).map X)

include hT
omit [DecidableEq K] in
private theorem local_block (ρ : QIT.State (E × B)) (i j : E) :
    block (twirlState U H ρ).matrix i j = T.map (block ρ.matrix i j) := by
  rw [twirl_block, hT, KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, smul_sum]
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_natCast]

omit [DecidableEq K] in
private theorem local_output (ρ : DensityMatrix (E × B)) :
    twirlState U H (toState ρ) =
      toState ((KrausChannel.identity.tensor T).output ρ) := by
  apply QIT.State.ext
  ext ⟨i, x⟩ ⟨j, y⟩ : 1
  change block (twirlState U H (toState ρ)).matrix i j x y =
    block ((KrausChannel.identity.tensor T).map ρ.matrix) i j x y
  rw [local_block U H T hT]
  simp only [KrausChannel.map, Fintype.sum_prod_type, Fintype.sum_unique, block, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  exact congrArg (fun X : Matrix B B ℂ => X x y) (block_local ρ.matrix (T.kraus k) i j).symm

end Local

private theorem normalized {D : Type} [Fintype D] [DecidableEq D] (ψ : QIT.PureVector D) :
    ∑ i, Complex.normSq (ψ.amp i) = 1 := by
  have h := ψ.trace_rankOne_eq_one
  change (∑ i, ψ.amp i * star (ψ.amp i)) = 1 at h
  have term (i) : ψ.amp i * star (ψ.amp i) = (Complex.normSq (ψ.amp i) : ℂ) :=
    Complex.mul_conj _
  simp_rw [term] at h
  exact_mod_cast h

/-- The complementary channel of the reference identity has a singleton
output. Removing it leaves the original complementary output on the marginal. -/
private theorem complement {E : Type} [Fintype E] [DecidableEq E]
    (T : KrausChannel B B K) (ρ : DensityMatrix (E × B)) (σ : DensityMatrix B)
    (marginal : QIT.partialTraceA ρ.matrix = σ.matrix) :
    (((KrausChannel.identity.tensor T).complementary.output ρ).reindex
      (Equiv.uniqueProd K Unit)) = T.complementary.output σ := by
  apply DensityMatrix.ext
  let I : KrausChannel E E Unit := KrausChannel.identity
  calc
    _ = QIT.partialTraceA ((I.tensor T).complementary.output ρ).matrix := by
      ext x y : 1
      simp only [QIT.partialTraceA, Fintype.sum_unique]
      rfl
    _ = _ := by
      rw [KrausChannel.output_matrix, KrausChannel.complementary_tensor_map,
        DeterministicCatalogue.partialTraceA_tensor_map, marginal]
      rfl

/-- Purify the input once, before choosing the noise subgroup. -/
theorem reference_outputs (σ : DensityMatrix B) (U : G → unitary (Matrix B B ℂ)) :
    ∃ (E : Type) (_ : Fintype E) (_ : DecidableEq E) (ρ : QIT.State (E × B)),
      ρ.marginalA.vonNeumann = σ.vonNeumann / Real.log 2 ∧
      ∀ (H : AddSubgroup G) (T : KrausChannel B B K),
        (∀ X, T.map X = (KrausChannel.uniformUnitary (fun a : H => U a.val)).map X) →
        (T.complementary.output σ).vonNeumann / Real.log 2 = (twirlState U H ρ).vonNeumann := by
  let ψ := (toState σ).canonicalPurification
  have h : QIT.partialTraceA ψ.state.matrix = σ.matrix := (toState σ).canonicalPurification_purifies
  refine ⟨B, inferInstance, inferInstance, ψ.state, ?_, ?_⟩
  · have right : ψ.state.marginalB = toState σ := QIT.State.ext h
    rw [QIT.State.pureVector_marginalA_vonNeumann_eq_marginalB, right, state_bits]
  intro H T hT
  let P := pureState ψ.amp (normalized ψ)
  have rep : ψ.state = toState P := by apply QIT.State.ext; rfl
  rw [rep, local_output U H T hT, state_bits, ← complement T P σ h,
    DensityMatrix.reindex_entropy]
  exact congrArg (fun v => v / Real.log 2)
    ((KrausChannel.identity.tensor T).pure_output_complementary_entropy_eq
      ψ.amp (normalized ψ)).symm

omit [DecidableEq K] in
/-- A singleton reference identifies the direct branch with the same twirl. -/
theorem direct_outputs (σ : DensityMatrix B) (U : G → unitary (Matrix B B ℂ)) :
    ∃ ρ : QIT.State (Unit × B), ρ.vonNeumann = σ.vonNeumann / Real.log 2 ∧
      ∀ (H : AddSubgroup G) (T : KrausChannel B B K),
        (∀ X, T.map X = (KrausChannel.uniformUnitary (fun a : H => U a.val)).map X) →
        (T.output σ).vonNeumann / Real.log 2 = (twirlState U H ρ).vonNeumann := by
  let e := (Equiv.uniqueProd B Unit).symm
  refine ⟨(toState σ).reindex e, ?_, fun H T hT => ?_⟩
  · rw [QIT.State.vonNeumann_reindex, state_bits]
  have eq : twirlState U H ((toState σ).reindex e) = (toState (T.output σ)).reindex e := by
    apply QIT.State.ext
    ext ⟨i, x⟩ ⟨j, y⟩ : 1
    exact congrArg (fun X : Matrix B B ℂ => X x y)
      (local_block U H T hT ((toState σ).reindex e) i j)
  rw [eq, QIT.State.vonNeumann_reindex, state_bits]

end Noncomputability.ReferencePurity
end

/- Noncomputability.SwitchBoth -/
section
/-! # Switched entropy bounds for the receiver and the environment -/

namespace Noncomputability.Mask
open Nonadditivity Channels Entropy RealPauli ReferencePurity Finset
open scoped Classical

/-- Use the joint entropy with a trivial reference for the receiver and the
reference entropy of a purification for the environment. Both give the same
input-dependent lower bound on the mean branch entropy in bits. -/
theorem switched_both {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    {b m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d)
    (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (A : Dual (portWidths d n) → unitary (Register b m))
    (act : ActsBySigns (portWidths d n) e A)
    (hc : Fintype.card Ω = 60) (small : ∀ S, nullity (portWidths d n) e S ≤ 240*n)
    {K : Type} [Fintype K] [DecidableEq K]
    (T : (Fin n → SwitchFlag d) → KrausChannel (Survival.Rows b m) (Survival.Rows b m) K)
    (impl : ∀ u X, (T u).map X = (KrausChannel.uniformUnitary
      (fun a : erase (portWidths d n) (flagEquiv d n (choice d R ∘ u)) => A a.val)).map X)
    (σ : DensityMatrix (Survival.Rows b m)) :
    let D := ((b*m : ℕ) : ℝ)
    let lower := D - p*(D - σ.vonNeumann / Real.log 2) - 180*(1-p)*n
    (lower ≤ ∑ u, (∏ j, switchWeight d p (u j)) * (((T u).output σ).vonNeumann / Real.log 2)) ∧
    (lower ≤ ∑ u, (∏ j, switchWeight d p (u j)) *
      (((T u).complementary.output σ).vonNeumann / Real.log 2)) := by
  intro D lower
  let H (u : Fin n → SwitchFlag d) := erase (portWidths d n) (flagEquiv d n (choice d R ∘ u))
  have bound {E : Type} [Fintype E] [DecidableEq E] (ρ : QIT.State (E × Survival.Rows b m))
      (hρ : σ.vonNeumann / Real.log 2 ≤ max ρ.vonNeumann ρ.marginalA.vonNeumann) :
      lower ≤ ∑ u, (∏ j, switchWeight d p (u j)) * (twirlState A (H u) ρ).vonNeumann := by
    refine le_trans ?_ (switched_reference d n p hp hp1 R e A act hc small ρ)
    have eq : lower = (1-p)*(D - 180*n) + p*(σ.vonNeumann / Real.log 2) := by
      unfold lower
      ring
    rw [eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hρ hp)
  constructor
  · obtain ⟨ρ, hρ, out⟩ := direct_outputs (K := K) σ A
    refine (bound ρ (hρ.ge.trans (le_max_left _ _))).trans_eq ?_
    exact sum_congr rfl fun u _ => congrArg (fun s => (∏ j, switchWeight d p (u j)) * s)
      (out (H u) (T u) (impl u)).symm
  · obtain ⟨E, _, _, ρ, hρ, out⟩ := reference_outputs (K := K) σ A
    refine (bound ρ (hρ.ge.trans (le_max_right _ _))).trans_eq ?_
    exact sum_congr rfl fun u _ => congrArg (fun s => (∏ j, switchWeight d p (u j)) * s)
      (out (H u) (T u) (impl u)).symm

end Noncomputability.Mask
end

/- Noncomputability.SwitchProfile -/
section
/-! # The fair mean and submodularity of the switched profile -/

namespace Noncomputability.Mask
open Nonadditivity FlagEntropy Purity RealPauli ReferencePurity Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1400000

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)

/-- Pair each retained set with its complement before exchanging the two
averages. The identity does not require a sign condition on the weights. -/
private theorem fair_profile {I : Type} [Fintype I] (w : I → ℝ) (f : I → Finset Ω → ℝ) :
    (∑ S, ((∑ i, w i * f i S) - 2 * (width d univ : ℝ) + width d S)) /
        Fintype.card (Finset Ω) =
      (∑ i, w i * ((∑ S, f i S) / Fintype.card (Finset Ω))) - 3 * (width d univ : ℝ) / 2 := by
  let C : Equiv.Perm (Finset Ω) := ⟨fun s => sᶜ, fun s => sᶜ, compl_compl, compl_compl⟩
  have pair (S : Finset Ω) : (width d S : ℝ) + width d (C S) = (width d univ : ℝ) := by
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ) (sum_add_sum_compl S d)
  have h := sum_congr (s₁ := univ) rfl fun S _ => pair S
  rw [sum_add_distrib, Equiv.sum_comp C (fun S => (width d S : ℝ)), sum_const,
    card_univ, nsmul_eq_mul] at h
  have swap : (∑ S, ∑ i, w i * f i S) / Fintype.card (Finset Ω) =
      ∑ i, w i * ((∑ S, f i S) / Fintype.card (Finset Ω)) := by
    rw [sum_comm, sum_div]
    exact sum_congr rfl fun _ _ => by rw [← mul_sum, mul_div_assoc]
  have nz : (Fintype.card (Finset Ω) : ℝ) ≠ 0 := by positivity
  rw [← swap, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    div_eq_iff nz, sub_mul, div_mul_cancel₀ _ nz]
  linarith only [h]

variable (n : ℕ) {b m : ℕ} (p : ℝ) (R : Fin 3 → Flag d)
    (A : Dual (portWidths d n) → unitary (Register b m)) (ρ : QIT.State (PairRows b m))

theorem switch_profile_mean :
    (∑ S, switchProfile d n p R A ρ S) / Fintype.card (Finset (Fin n × Ω)) =
      productExcess d n p R A ρ :=
  fair_profile (portWidths d n) (fun u : Fin n → SwitchFlag d => ∏ j, switchWeight d p (u j))
    (fun u S => (twirlState A (forget (portWidths d n) S)
      (afterSecond (portWidths d n) A ρ (flagEquiv d n (choice d R ∘ u)))).vonNeumann)

theorem switch_profile_sub (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (act : ActsBySigns (portWidths d n) e A) (S T : Finset (Fin n × Ω)) :
    switchProfile d n p R A ρ (S ∩ T) + switchProfile d n p R A ρ (S ∪ T) ≤
      switchProfile d n p R A ρ S + switchProfile d n p R A ρ T := by
  let D := portWidths d n
  let f (L : Finset (Fin n × Ω)) :=
    ∑ u : Fin n → SwitchFlag d, (∏ j, switchWeight d p (u j)) *
      (twirlState A (forget D L) (afterSecond D A ρ (flagEquiv d n (choice d R ∘ u)))).vonNeumann
  have sub : f (S ∩ T) + f (S ∪ T) ≤ f S + f T := by
    unfold f
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun j _ => switchWeight_nonneg d p hp hp1 (u j))
    apply (mul_le_mul_iff_left₀ (Real.log_pos one_lt_two)).mp
    unfold twirlState
    rw [add_mul, add_mul, toState_entropy, toState_entropy, toState_entropy, toState_entropy]
    exact retain_submodular D (onFirst D A) (first_projective D e A act)
      (density (afterSecond D A ρ (flagEquiv d n (choice d R ∘ u)))) S T
  have widths : (width D (S ∪ T) : ℝ) + width D (S ∩ T) = width D S + (width D T : ℝ) := by
    unfold width
    rw [← Nat.cast_add, ← Nat.cast_add, sum_union_inter]
  change (f (S ∩ T) - 2 * (width D univ : ℝ) + width D (S ∩ T)) +
      (f (S ∪ T) - 2 * (width D univ : ℝ) + width D (S ∪ T)) ≤
    (f S - 2 * (width D univ : ℝ) + width D S) + (f T - 2 * (width D univ : ℝ) + width D T)
  linarith only [sub, widths]

end Noncomputability.Mask
end

/- Noncomputability.EmptySecond -/
section
/-! # Erasing the first register after an arbitrary second-side twirl -/
namespace Noncomputability.Mask
open ReferencePurity RealPauli Survival Finset
open scoped Classical Matrix

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

/-- Summing the diagonal reference blocks commutes with every local twirl. -/
private theorem trace_twirl {E B G : Type} [Fintype E] [DecidableEq E]
    [Fintype B] [DecidableEq B] [AddGroup G] [Fintype G]
    (U : G → unitary (Matrix B B ℂ)) (K : AddSubgroup G) (ρ : QIT.State (E × B)) :
    twirlState U K (ρ.marginalB.reindex (Equiv.uniqueProd B Unit).symm) =
      (twirlState U K ρ).marginalB.reindex (Equiv.uniqueProd B Unit).symm := by
  let f := (Equiv.uniqueProd B Unit).symm
  have diag (σ : QIT.State (E × B)) :
      σ.marginalB.matrix = ∑ i, block σ.matrix i i := by
    ext x y : 1
    rw [Matrix.sum_apply]
    rfl
  apply QIT.State.ext
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  change block (twirlState U K (ρ.marginalB.reindex f)).matrix i j x y =
    (twirlState U K ρ).marginalB.matrix x y
  have single : block (ρ.marginalB.reindex f).matrix i j = ρ.marginalB.matrix := rfl
  rw [twirl_block, single, diag ρ, diag (twirlState U K ρ)]
  simp only [twirl_block, Matrix.mul_sum, Matrix.sum_mul, ← Finset.smul_sum]
  rw [sum_comm]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (U : Dual d → unitary (RealPauli.Register b m))
    (act : ActsBySigns d e U)

include act

theorem empty_second (ρ : QIT.State (PairRows b m)) (K : AddSubgroup (Dual d)) :
    (twirlState U (forget d ∅) ((twirlState U K ρ).reindex (Equiv.prodComm _ _))).vonNeumann =
      ((b*m : ℕ) : ℝ) +
        (twirlState U K (ρ.marginalB.reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann := by
  let σ := (twirlState U K ρ).marginalB
  have view := Control.spectator_reindex σ σ (Equiv.refl (Rows b m))
    (Equiv.refl (Rows b m)) (QIT.State.ext rfl)
  have dim : (Fintype.card (Rows b m) : ℝ) = (2 : ℝ)^(b*m) := by
    simp [Rows, Sharing.Word, ZMod.card, pow_mul]
  rw [empty_twirl d e U act, trace_twirl U K ρ, QIT.State.vonNeumann_reindex]
  change (σ.prod (QIT.State.maximallyMixed (Rows b m))).vonNeumann = _ + σ.vonNeumann
  rw [Control.spectator_entropy _ _ _ view, QIT.log2, dim, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne', add_comm]

theorem full_first (τ : QIT.State (PairRows b m)) :
    twirlState U (forget d Finset.univ) τ = τ := by
  apply coeff_ext (fun x => W (e x)) (pauli_basis d e)
  intro x
  rw [retain_coeff d e univ U act τ x, if_pos (subset_univ _)]

end Noncomputability.Mask
end

/- Noncomputability.SwitchProfileEnds -/
section
/-! # Endpoint bounds for the switched profile on a pure input -/
namespace Noncomputability.Mask
open Nonadditivity Channels FlagEntropy RealPauli ReferencePurity Finset
open scoped Classical

set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

/-- The two reference estimates have the same deficit because the two
marginals of a pure input have equal entropy. -/
theorem switch_profile_ends {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    {b m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d)
    (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (A : Dual (portWidths d n) → unitary (Register b m))
    (act : ActsBySigns (portWidths d n) e A)
    (hc : Fintype.card Ω = 60) (small : ∀ S, nullity (portWidths d n) e S ≤ 240*n)
    (v : PairRows b m → ℂ) (hv : ∑ x, Complex.normSq (v x) = 1) :
    let ρ := toState (pureState v hv)
    let Δ := ((b*m : ℕ) : ℝ) - ρ.marginalA.vonNeumann
    let K := p*Δ + 180*(1-p)*n
    let f := switchProfile d n p R A ρ;
    -K ≤ f ∅ ∧ -K ≤ f Finset.univ := by
  intro ρ Δ K f
  let D := ((b*m : ℕ) : ℝ)
  let H (u : Fin n → SwitchFlag d) := erase (portWidths d n) (flagEquiv d n (choice d R ∘ u))
  let w (u : Fin n → SwitchFlag d) := ∏ j, switchWeight d p (u j)
  have one : ∑ u, w u = 1 := by
    simpa [w, switchWeight_sum] using (Fintype.prod_sum (fun _ : Fin n => switchWeight d p)).symm
  have bound {E : Type} [Fintype E] [DecidableEq E] (τ : QIT.State (E × Survival.Rows b m))
      (hτ : ρ.marginalA.vonNeumann ≤ max τ.vonNeumann τ.marginalA.vonNeumann) :
      D - K ≤ ∑ u, w u * (twirlState A (H u) τ).vonNeumann := by
    refine le_trans ?_ (switched_reference d n p hp hp1 R e A act hc small τ)
    have eq : D - K = (1-p)*(D - 180*n) + p*ρ.marginalA.vonNeumann := by
      unfold K Δ D
      ring
    rw [eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hτ hp)
  constructor
  · let σ := ρ.marginalB.reindex (Equiv.uniqueProd _ Unit).symm
    have same : σ.vonNeumann = ρ.marginalA.vonNeumann := by
      unfold σ
      rw [QIT.State.vonNeumann_reindex]
      exact pure_sides v hv
    have low := bound σ (same.ge.trans (le_max_left _ _))
    have zero : width (portWidths d n) ∅ = 0 := by simp [width]
    simp only [f, switchProfile, afterSecond, empty_second _ e A act, full_width _ e, zero,
      Nat.cast_zero, add_zero]
    change -K ≤ (∑ u, w u * (D + (twirlState A (H u) σ).vonNeumann)) - 2*D
    simp only [mul_add, sum_add_distrib, ← sum_mul, one, one_mul]
    linarith only [low]
  · have low := bound ρ (le_max_right _ _)
    simp only [f, switchProfile, full_first _ e A act, afterSecond,
      QIT.State.vonNeumann_reindex, full_width _ e]
    change -K ≤ (∑ u, w u * (twirlState A (H u) ρ).vonNeumann) - 2*D + D
    linarith only [low]

end Noncomputability.Mask
end

/- Noncomputability.SwitchSlack -/
section
/-! # Controlling the submodularity gap by the fair mean -/

namespace Noncomputability
open Finset

/-- Only the empty and full set need lower bounds. Submodularity with
the complement of U replaces the contribution of W by that of Uᶜ. -/
theorem Sampling.disjoint_slack {I : Type*} [DecidableEq I] [Fintype I]
    (f : Finset I → ℝ) (sub : ∀ U W, f (U ∩ W) + f (U ∪ W) ≤ f U + f W)
    (K : ℝ) (low : -K ≤ f ∅) (high : -K ≤ f univ)
    (U W : Finset I) (h : Disjoint U W) :
    f U + f W - f (U ∪ W) - f ∅ ≤ 4 * ((∑ S, f S) / Fintype.card (Finset I) + K) := by
  have meet : (U ∪ W) ∩ Uᶜ = W := by
    ext i
    have sep : i ∈ W → i ∉ U := fun hi => disjoint_left.mp h.symm hi
    simp only [mem_inter, mem_union, mem_compl]
    tauto
  have join : (U ∪ W) ∪ Uᶜ = univ := by ext i; simp; tauto
  have step := sub (U ∪ W) Uᶜ
  rw [meet, join] at step
  linarith only [step, Sampling.fair_mean f sub U, low, high]

namespace Mask
open Nonadditivity Channels FlagEntropy RealPauli

/-- For disjoint groups of registers, the submodularity gap is at most
four times the sum of the switched excess and the endpoint correction. -/
theorem switch_slack {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    {b m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (R : Fin 3 → Flag d)
    (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (A : Dual (portWidths d n) → unitary (Register b m))
    (act : ActsBySigns (portWidths d n) e A)
    (hc : Fintype.card Ω = 60) (small : ∀ S, nullity (portWidths d n) e S ≤ 240*n)
    (v : PairRows b m → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
    let ρ := toState (pureState v hv)
    let Δ := ((b*m : ℕ) : ℝ) - ρ.marginalA.vonNeumann
    let K := p*Δ + 180*(1-p)*n
    let f := switchProfile d n p R A ρ
    (-K ≤ f ∅) ∧ -K ≤ f univ ∧ ∀ U W, Disjoint U W →
      f U + f W - f (U ∪ W) - f ∅ ≤ 4*(productExcess d n p R A ρ + K) := by
  intro ρ Δ K f
  obtain ⟨low, high⟩ := switch_profile_ends d n p hp hp1 R e A act hc small v hv
  refine ⟨low, high, ?_⟩
  rw [← switch_profile_mean d n p R A ρ]
  exact Sampling.disjoint_slack f (switch_profile_sub d n p R A ρ hp hp1 e act) K low high

end Mask
end Noncomputability
end

/- Noncomputability.SwitchUpgrade -/
section
/-! # Replacing whole first ports by identities

First sample a fair subset of the individual blocks. Upgrading a port
then adds every block on that port to the retained set. The chord bound
uses only the common marginal probability of an upgrade.
-/

namespace Noncomputability.Mask
open RealPauli Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

private theorem upgrade_at {n : ℕ} (f : Finset (Fin n × Ω) → ℝ)
    (sub : ∀ S T, f (S ∩ T) + f (S ∪ T) ≤ f S + f T)
    {r : ℝ} (w : Switching.Law n r) (S : Finset (Fin n × Ω)) :
    (1-r) * f S + r * f univ ≤ ∑ U, w.mass U * f (S ∪ (U ×ˢ univ)) := by
  let addPorts (U : Finset (Fin n)) := S ∪ (U ×ˢ (univ : Finset Ω))
  have sub' (U V : Finset (Fin n)) :
      f (addPorts (U ∩ V)) + f (addPorts (U ∪ V)) ≤ f (addPorts U) + f (addPorts V) := by
    have meet : addPorts (U ∩ V) = addPorts U ∩ addPorts V := by
      ext ⟨j,i⟩
      simp only [addPorts, mem_union, mem_inter, mem_product, mem_univ, and_true]
      tauto
    have join : addPorts (U ∪ V) = addPorts U ∪ addPorts V := by
      ext ⟨j,i⟩
      simp only [addPorts, mem_union, mem_product, mem_univ, and_true]
      tauto
    rw [meet, join]
    exact sub _ _
  have h := Sampling.chord (fun U => f (addPorts U)) sub' w.mass w.nonneg w.one
    id r w.marginal univ
  have cover : S ∪ univ = univ := by ext; simp
  simpa [addPorts,cover] using h

variable (d : Ω → ℕ) (n : ℕ) {b m : ℕ} (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (R : Fin 3 → Flag d) (e : Label (portWidths d n) ≃+ Survival.Label b m)
    (A : Dual (portWidths d n) → unitary (Register b m)) (act : ActsBySigns (portWidths d n) e A)
    (ρ : QIT.State (PairRows b m))

include hp hp1 act

theorem upgrade_mean_of_law {r : ℝ} (w : Switching.Law n r) :
    (1-r) * productExcess d n p R A ρ + r * switchProfile d n p R A ρ univ ≤
      (∑ S, ∑ U, w.mass U * switchProfile d n p R A ρ (S ∪ (U ×ˢ univ))) /
        Fintype.card (Finset (Fin n × Ω)) := by
  have step := upgrade_at (switchProfile d n p R A ρ)
    (switch_profile_sub d n p R A ρ hp hp1 e act) w
  have bound := sum_le_sum (s := univ) fun S _ => step S
  have avg := div_le_div_of_nonneg_right bound
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Finset (Fin n × Ω))))
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, add_div,
    mul_div_assoc (1-r), switch_profile_mean, mul_div_cancel_left₀ _ (by positivity)] at avg
  exact avg

/-- The provisional retained set for the first channel, before activation. -/
theorem upgrade_mean (w : Switching.Law n (3/5)) :
    (2/5) * productExcess d n p R A ρ + (3/5) * switchProfile d n p R A ρ univ ≤
      (∑ S, ∑ U, w.mass U * switchProfile d n p R A ρ (S ∪ (U ×ˢ univ))) /
        Fintype.card (Finset (Fin n × Ω)) := by
  rw [show (2/5 : ℝ) = 1 - 3/5 by norm_num]
  exact upgrade_mean_of_law d n p hp hp1 R e A act ρ w

end Noncomputability.Mask
end

/- Noncomputability.UniformProduct -/
section
/-! # Independent uniform mixtures of tensor products -/

namespace Noncomputability.Mask
open Nonadditivity Channels Finset
open scoped Matrix

private theorem uniform_single {A K : Type} [Fintype A] [DecidableEq A]
    [Fintype K] [Nonempty K] (U : K → unitary (Matrix A A ℂ)) (i j x y : A) :
    (KrausChannel.uniformUnitary U).map (Matrix.single i j 1) x y =
      ∑ k, (U k).val x i * star ((U k).val y j) / (Fintype.card K : ℂ) := by
  rw [KrausChannel.uniformUnitary, KrausChannel.randomUnitary_map, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum_eq_single_of_mem j (mem_univ _)]
  · rw [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply,
      one_div, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv, mul_comm]
  · intro t _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, zero_mul]

/-- The matrix-unit response factors across the ports, even when the
local mixing sets differ and the product basis has been renumbered. -/
theorem uniform_product {n : ℕ} {A X K : Type} {H : Fin n → Type}
    [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] [Fintype K] [Nonempty K]
    [∀ a, Fintype (H a)] [∀ a, Nonempty (H a)]
    (e : X ≃ (Fin n → A)) (U : ∀ a, H a → unitary (Matrix A A ℂ))
    (V : K → unitary (Matrix X X ℂ)) (p : (∀ a, H a) ≃ K)
    (act : ∀ h x y, (V (p h)).val x y = ∏ a, (U a (h a)).val (e x a) (e y a))
    (i j x y : X) :
    (KrausChannel.uniformUnitary V).map (Matrix.single i j 1) x y =
      ∏ a, (KrausChannel.uniformUnitary (U a)).map
        (Matrix.single (e i a) (e j a) 1) (e x a) (e y a) := by
  simp only [uniform_single]
  rw [← p.sum_comp, Fintype.prod_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [act, act, star_prod, ← Fintype.card_congr p, Fintype.card_pi,
    Nat.cast_prod, prod_div_distrib, prod_mul_distrib]

end Noncomputability.Mask
end

/- Noncomputability.PortFlagsProduct -/
section
/-! # Collecting independent public flags across a block of ports -/

namespace Noncomputability.Mask
open Nonadditivity Channels Sharing

/-- Collecting the output flags into one string gives the flagged product channel
on every matrix, including inputs entangled across ports. -/
theorem flags_product {n : ℕ} {A B X Y K F : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [Fintype X] [DecidableEq X]
    [Fintype Y] [Fintype K] [Fintype F] [DecidableEq F]
    (e : X ≃ (Fin n → A)) (f : Y ≃ (Fin n → B))
    (p : FlagLaw F) (N : F → KrausChannel A B K) (Z : Matrix X X ℂ) :
    (productAlong e ((Equiv.prodCongr (Equiv.refl (Fin n → F)) f).trans
      (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => flagged p N)).map Z =
    (flagged (p.block n) (fun g : Fin n → F => productAlong e f (N ∘ g))).map Z := by
  apply Channel.map_eq_of_units
  intro i j
  ext ⟨u, x⟩ ⟨v, y⟩ : 1
  rw [product_single, flagged_entry]
  change (∏ k, (flagged p N).map (Matrix.single (e i k) (e j k) 1)
    (u k, f x k) (v k, f y k)) = _
  simp only [flagged_entry]
  by_cases h : u = v
  · subst v
    simp only [if_true, product_single, Function.comp_apply, Finset.prod_mul_distrib,
      FlagLaw.block, Purity.productLaw, Complex.ofReal_prod]
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, u k ≠ v k := not_forall.mp (fun H => h (funext H))
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

end Noncomputability.Mask
end

/- Noncomputability.PortMatrix -/
section
/-! # Product action of the one-port displacements in the flattened basis -/

namespace Noncomputability.Mask
noncomputable section
open RealPauli Finset
open scoped Matrix

/-- Split a single long row into n one-row registers. -/
private def splitRows (b n : ℕ) : Survival.Rows (b*n) 1 ≃ (Fin n → Survival.Rows b 1) where
  toFun x j _ := (flatRows b n).symm x j
  invFun y := flatRows b n (fun j => y j 0)
  left_inv x := (flatRows b n).apply_symm_apply x
  right_inv y := by
    funext j k
    change (flatRows b n).symm (flatRows b n (fun i => y i 0)) j = y j k
    rw [AddEquiv.symm_apply_apply, Fin.eq_zero k]

private def portProduct {b n : ℕ} (A : Fin n → Register b 1) : Register (b*n) 1 :=
  fun x y => ∏ j, A j (splitRows b n x j) (splitRows b n y j)

private theorem portProduct_mul {b n : ℕ} (A B : Fin n → Register b 1) :
    portProduct A * portProduct B = portProduct (fun j => A j * B j) := by
  ext x y : 1
  rw [Matrix.mul_apply, ← (splitRows b n).symm.sum_comp]
  simp only [portProduct, Equiv.apply_symm_apply, ← prod_mul_distrib, Matrix.mul_apply]
  rw [Fintype.prod_sum]

private theorem portProduct_star {b n : ℕ} (A : Fin n → Register b 1) :
    (portProduct A)ᴴ = portProduct (fun j => (A j)ᴴ) := by
  ext x y : 1
  simp only [portProduct, Matrix.conjTranspose_apply, star_prod]

private theorem portProduct_one (b n : ℕ) :
    portProduct (fun _ : Fin n => (1 : Register b 1)) = 1 := by
  ext x y : 1
  simp only [portProduct, Matrix.one_apply, Fintype.prod_ite_zero, prod_const_one, ← funext_iff,
    (splitRows b n).injective.eq_iff]

variable {Ω : Type} (d : Ω → ℕ) (n : ℕ) {b : ℕ}

theorem portMatrix_unitary (U : Dual d → unitary (Register b 1)) (f : Fin n → Dual d) :
    portMatrix d n U f ∈ unitary (Register (b*n) 1) := by
  let A (j : Fin n) := (U (f j)).val
  have local_unit (j : Fin n) : (A j)ᴴ * A j = 1 := (U (f j)).property.1
  have unit : (portProduct A)ᴴ * portProduct A = 1 := by
    rw [portProduct_star, portProduct_mul]
    simp only [local_unit]
    exact portProduct_one b n
  exact ⟨unit, mul_eq_one_comm.mp unit⟩

private theorem flat_product (e : Label d ≃+ Survival.Label b 1)
    (x : Label (portWidths d n)) :
    W (flatEquiv d e n x) = portProduct (fun j => W (e (fun i => x (j,i)))) := by
  ext u v : 1
  obtain ⟨u, rfl⟩ := (flatRows b n).surjective u
  obtain ⟨v, rfl⟩ := (flatRows b n).surjective v
  rw [flat_W, port_w]
  simp only [portProduct, splitRows, Equiv.coe_fn_mk, AddEquiv.symm_apply_apply, singleW]

/-- Conjugation multiplies the local signs, giving the single character
obtained by summing the binary exponents. -/
theorem portMatrix_action (e : Label d ≃+ Survival.Label b 1)
    (U : Dual d → unitary (Register b 1)) (act : ActsBySigns d e U)
    (f : Fin n → Dual d) (x : Label (portWidths d n)) :
    (portMatrix d n U f)ᴴ * W (flatEquiv d e n x) * portMatrix d n U f =
      sign (portSum d n f x) • W (flatEquiv d e n x) := by
  rw [show portMatrix d n U f = portProduct (fun j => (U (f j)).val) from rfl,
      flat_product, portProduct_star, portProduct_mul, portProduct_mul]
  have local_action (j : Fin n) := act (f j) (fun i => x (j,i))
  simp only [local_action]
  rw [show portSum d n f x = ∑ j, f j (fun i => x (j,i)) from rfl, Control.array_sign]
  ext u v : 1
  simp only [portProduct, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

end
end Noncomputability.Mask
end

/- Noncomputability.PortImplementation -/
section
/-! # A fixed realization at all lengths

The same one-port actions are used in every tensor position. Each
of the two kinds of ordinary mask averages over a product of the
corresponding one-port subgroups. These are bijections of index sets,
so they preserve the uniform probabilities as well as the operators.
-/
namespace Noncomputability.Mask
open RealPauli
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {Ω : Type} (d : Ω → ℕ) (n : ℕ) {b : ℕ}

private theorem subgroup_product (H : Fin n → AddSubgroup (Dual d))
    (K : AddSubgroup (Dual (portWidths d n)))
    (mem : ∀ f, portSum d n f ∈ K ↔ ∀ j, f j ∈ H j) :
    ∃ p : (∀ j, ↥(H j)) ≃ ↥K, ∀ f, (p f).val = portSum d n (fun j => (f j).val) := by
  let p : (∀ j, ↥(H j)) → ↥K :=
    fun f => ⟨portSum d n (fun j => (f j).val), (mem _).mpr (fun j => (f j).property)⟩
  have bij : Function.Bijective p := by
    constructor
    · intro f g h
      have eq : portSum d n (fun j => (f j).val) = portSum d n (fun j => (g j).val) :=
        congrArg Subtype.val h
      funext j
      exact Subtype.ext (congrFun (portSum_injective d n eq) j)
    · intro g
      obtain ⟨v,hv⟩ := portSum_surjective d n g.val
      have valid := (mem v).mp (hv.symm ▸ g.property)
      exact ⟨fun j => ⟨v j,valid j⟩, Subtype.ext hv⟩
  exact ⟨Equiv.ofBijective p bij,fun _ => rfl⟩

variable [Fintype Ω]

theorem port_implementation [DecidableEq Ω] (e : Mask.Label d ≃+ Survival.Label b 1)
    (U : Dual d → unitary (Register b 1)) (act : ActsBySigns d e U) :
    ∃ A : Dual (portWidths d n) → unitary (Register (b*n) 1),
      ActsBySigns (portWidths d n) (flatEquiv d e n) A ∧
      (∀ f, (A (portSum d n f)).val = portMatrix d n U f) ∧
      (∀ S : Finset (Fin n × Ω),
        ∃ p : (∀ j, ↥(forget d (portSet S j))) ≃ ↥(forget (portWidths d n) S),
          ∀ f, (A (p f)).val = portMatrix d n U (fun j => (f j).val)) ∧
      (∀ g : Fin n → Flag d,
        ∃ p : (∀ j, ↥(erase d (g j))) ≃ ↥(erase (portWidths d n) (flagEquiv d n g)),
          ∀ f, (A (p f)).val = portMatrix d n U (fun j => (f j).val)) := by
  let E := Equiv.ofBijective (portSum d n) ⟨portSum_injective d n, portSum_surjective d n⟩
  let A (φ) : unitary (Register (b*n) 1) :=
    ⟨portMatrix d n U (E.symm φ), portMatrix_unitary d n U (E.symm φ)⟩
  have tensor (f) : (A (portSum d n f)).val = portMatrix d n U f :=
    congrArg (portMatrix d n U) (E.symm_apply_apply f)
  refine ⟨A,?_,tensor,?_,?_⟩
  · intro φ x
    obtain ⟨f,rfl⟩ := portSum_surjective d n φ
    rw [tensor]
    exact portMatrix_action d n e U act f x
  · intro S
    obtain ⟨p,hp⟩ := subgroup_product d n _ _ (portSum_forget d n S)
    exact ⟨p,fun f => by rw [hp f,tensor]⟩
  · intro g
    obtain ⟨p,hp⟩ := subgroup_product d n _ _ (portSum_erase d n g)
    exact ⟨p,fun f => by rw [hp f,tensor]⟩

end Noncomputability.Mask
end

/- Noncomputability.BlockAction -/
section
/-! # Reconstructing every flag block of the channel on an array

A matrix unit on the entire array factors into one unit per port.
Equality on these units suffices even when the input is entangled.
-/
namespace Noncomputability.Mask
open Nonadditivity Channels RealPauli Sharing
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {F K Ω σ : Type} [Fintype F] [DecidableEq F] [Fintype K]
    [Fintype Ω] [DecidableEq Ω] [DecidableEq σ] {b : ℕ} (d : Ω → ℕ)

theorem block_action (p : FlagLaw F)
    (T : F → KrausChannel (Survival.Rows b 1) (Survival.Rows b 1) K)
    (U : Dual d → unitary (Register b 1)) (L : F → AddSubgroup (Dual d))
    (localMap : ∀ i X, (T i).map X =
      (KrausChannel.uniformUnitary (fun a : L i => U a.val)).map X)
    (n : ℕ) (s : σ → Fin n → F) (prob : σ → ℝ)
    (H : σ → AddSubgroup (Dual (portWidths d n)))
    (V : Dual (portWidths d n) → unitary (Register (b*n) 1))
    (hs : Function.Bijective s) (law : ∀ i, prob i = ∏ j, p.weight (s i j))
    (impl : ∀ i, ∃ r : (∀ j, ↥(L (s i j))) ≃ ↥(H i),
      ∀ h, (V (r h)).val = portMatrix d n U (fun j => (h j).val)) :
    BlockAction p T d n s prob H V := by
  refine ⟨hs,fun i j X x y => ?_⟩
  rw [publicPower, flags_product, flagged_entry]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, if_pos rfl]
    change ((∏ j, p.weight (s i j) : ℝ) : ℂ) * _ = _
    rw [← law]
    obtain ⟨r,hr⟩ := impl i
    have same (Z : Register (b*n) 1) :
        (productAlong (splitPorts b n) (splitPorts b n) (T ∘ s i)).map Z =
        (KrausChannel.uniformUnitary (fun a : H i => V a.val)).map Z := by
      apply Channel.map_eq_of_units
      intro u v
      ext a c : 1
      rw [product_single, uniform_product (splitPorts b n)
        (fun j (z : L (s i j)) => U z.val) (fun z : H i => V z.val) r
        (fun f l m => congrFun (congrFun (hr f) l) m)]
      exact Finset.prod_congr rfl fun j _ => congrFun (congrFun
        (localMap (s i j) _) _) _
    rw [same]
  · rw [if_neg (hs.1.ne h), if_neg h]

theorem fair_law (p : FlagLaw (Finset Ω))
    (hp : ∀ S, p.weight S = (Fintype.card (Finset Ω) : ℝ)⁻¹)
    (n : ℕ) (S : Finset (Fin n × Ω)) :
    (Fintype.card (Finset (Fin n × Ω)) : ℝ)⁻¹ = ∏ j, p.weight (portSet S j) := by
  have e := Equiv.ofBijective _ (portSet_bijective (Ω := Ω) n)
  rw [Fintype.card_congr e, Fintype.card_fun]
  simp [hp]

end Noncomputability.Mask
end

/- Noncomputability.MaskProduct -/
section
/-! # Independent switches on an array of displacement masks -/
namespace Noncomputability.Mask
open Nonadditivity Channels RealPauli Sharing
open scoped Classical

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ) {b : ℕ}
    (U : Dual d → unitary (RealPauli.Register b 1)) (R : Fin 3 → Flag d)
    (T : SwitchFlag d → KrausChannel (Survival.Rows b 1) (Survival.Rows b 1) (Dual d))
    (localMap : ∀ u X, (T u).map X =
      (KrausChannel.uniformUnitary (fun a : erase d (choice d R u) => U a.val)).map X)
    (A : Dual (portWidths d n) → unitary (RealPauli.Register (b*n) 1))
    (impl : ∀ g : Fin n → Flag d,
      ∃ r : (∀ j, ↥(erase d (g j))) ≃ ↥(erase (portWidths d n) (flagEquiv d n g)),
        ∀ h, (A (r h)).val = portMatrix d n U (fun j => (h j).val))

include localMap impl

/-- This identity holds before multiplying by the public probability,
so it also describes branches of probability zero. -/
theorem switched_branch (u : Fin n → SwitchFlag d) (X : Register (b*n) 1) :
    (productAlong (splitPorts b n) (splitPorts b n) (T ∘ u)).map X =
      (KrausChannel.uniformUnitary (fun a : erase (portWidths d n)
        (flagEquiv d n (choice d R ∘ u)) => A a.val)).map X := by
  obtain ⟨r,hr⟩ := impl (choice d R ∘ u)
  apply Channel.map_eq_of_units
  intro i j
  ext x y : 1
  rw [product_single, uniform_product (splitPorts b n)
    (fun k (z : erase d (choice d R (u k))) => U z.val)
    (fun z : erase (portWidths d n) (flagEquiv d n (choice d R ∘ u)) => A z.val) r
    (fun f l m => congrFun (congrFun (hr f) l) m)]
  exact Finset.prod_congr rfl fun k _ => congrFun (congrFun (localMap (u k) _) _) _

/-- With the public flags retained, the block weights are the products
of the individual switch weights. -/
theorem switched_action (p : ℝ) (q : Sharing.FlagLaw (SwitchFlag d))
    (hq : ∀ u, q.weight u = switchWeight d p u) :
    BlockAction q T d n id (fun u => ∏ j, switchWeight d p (u j))
      (fun u => erase (portWidths d n) (flagEquiv d n (choice d R ∘ u))) A := by
  exact block_action d q T U (fun u => erase d (choice d R u)) localMap n id _ _ A
    Function.bijective_id (fun u => Finset.prod_congr rfl fun j _ => (hq (u j)).symm)
    (fun u => impl (choice d R ∘ u))

end Noncomputability.Mask
end

/- Noncomputability.TracePair -/
section
/-! # Nondegeneracy and port decomposition of the Pauli commutation form -/
namespace Noncomputability.Mask
open RealPauli

/-- A phase supported at one bit reads the corresponding shift bit,
and a shift supported there reads the phase bit. -/
theorem form_separates {Ω : Type} (d : Ω → ℕ) {b m : ℕ}
    (e : Label d ≃+ Survival.Label b m) (x : Label d)
    (h : ∀ y, commForm e.toAddMonoidHom x y = 0) : x = 0 := by
  have probe (z : Survival.Label b m) : cross (e x) z + cross z (e x) = 0 := by
    obtain ⟨y, rfl⟩ := e.surjective z
    exact h y
  apply e.injective
  rw [map_zero]
  apply Prod.ext <;> funext i j
  · simpa [cross, Survival.dot, ite_mul] using
      probe (0, fun k l => if l = j then if k = i then 1 else 0 else 0)
  · simpa [cross, Survival.dot, mul_ite] using
      probe ((fun k l => if l = j then if k = i then 1 else 0 else 0), 0)

/-- Flattening both strings preserves the sum of the portwise commutation signs. -/
theorem flat_form {Ω : Type} (d : Ω → ℕ) {b : ℕ} (e : Label d ≃+ Survival.Label b 1)
    (n : ℕ) (x y : Label (portWidths d n)) :
    commForm (flatEquiv d e n).toAddMonoidHom x y =
      ∑ k, commForm e.toAddMonoidHom (fun j => x (k,j)) (fun j => y (k,j)) := by
  change cross (flatLabels b n (portEquiv d e n x)) (flatLabels b n (portEquiv d e n y)) +
    cross (flatLabels b n (portEquiv d e n y)) (flatLabels b n (portEquiv d e n x)) = _
  rw [flat_cross, flat_cross, cross, cross, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold commForm
  rw [cross, cross, Fin.sum_univ_one, Fin.sum_univ_one]
  rfl

end Noncomputability.Mask
end

/- Noncomputability.CutSites -/
section
/-! # Widths and single-port physical labels of the measured cuts

For the control cut, every excluded register vanishes before the shear.
For the helper cut, just one graph input survives at each port. The
corresponding physical word includes all its control signs.
-/

namespace Noncomputability.Control
open Sharing Graph RandomPair Finset

theorem controlsSites_width (b n : ℕ) (S : Finset (Fin 3)) :
    Mask.width (Mask.portWidths (widths b) n) (controlsSites n S) = (b+b)*n*S.card := by
  rw [Mask.width, controlsSites, sum_image]
  · simp only [Mask.portWidths, widths, sum_const, card_product, card_univ, Fintype.card_fin,
      smul_eq_mul]
    ac_rfl
  · intro x _ y _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext h₁ (Sum.inl.inj (Sum.inl.inj h₂))

theorem helperSites_width (b : ℕ) {n : ℕ} (i : Fin n → Fin 56) :
    Mask.width (Mask.portWidths (widths b) n) (helperSites i) = (b+b)*n := by
  rw [Mask.width, helperSites, sum_image]
  · simp only [Mask.portWidths, widths, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm]
  · exact fun _ _ _ _ h => (Prod.mk.inj h).1

variable {b n : ℕ}

private theorem off_cut {v : Mask.Label (Mask.portWidths (widths b) n)}
    {S : Finset (Fin n × Site)} (hv : Mask.support (Mask.portWidths (widths b) n) v ⊆ S)
    (a : Fin n × Site) (ha : a ∉ S) : v a = 0 := by
  by_contra h
  exact ha (hv (mem_filter.mpr ⟨mem_univ a,h⟩))

theorem controlsSites_zero (S : Finset (Fin 3)) (v : Mask.Label (Mask.portWidths (widths b) n))
    (hv : Mask.support (Mask.portWidths (widths b) n) v ⊆ controlsSites n S)
    (j : Fin n) (k : Fin 3) (hk : k ∉ S) : v (j, .inl (.inl k)) = 0 := by
  apply off_cut hv
  simp [controlsSites, hk]

private theorem shear_controls (G : Help b →+ Ctrl b) (w : Fin 56 → Change (V b))
    (x : Ctrl b) : shear G kind w ((x,0),0) = ((x,0),0) := by
  have h : shear G kind w ((x,0),0) =
      ((x + G 0 + controlShift (0 : V b), (0 : V b)),
        helperChange w 0 + helperShift kind w 0) := rfl
  have hz : helperChange w 0 = 0 := by
    funext k
    exact Prod.ext (map_zero (w k)) rfl
  simpa only [map_zero, add_zero, hz] using h

variable (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))

theorem controlsSites_shear (S : Finset (Fin 3)) (v : Mask.Label (Mask.portWidths (widths b) n))
    (hv : Mask.support (Mask.portWidths (widths b) n) v ⊆ controlsSites n S) (j : Fin n) :
    shear (signs L) kind w (pack b (fun k => v (j,k))) =
      (((fun k => v (j,.inl (.inl k))),0),0) := by
  let x : Ctrl b := fun k => v (j,.inl (.inl k))
  have hp : pack b (fun k => v (j,k)) = ((x,0),0) := by
    refine Prod.ext (Prod.ext rfl ?_) ?_
    · change join b (v (j,.inr ())) = 0
      rw [off_cut hv (j,.inr ()) (by simp [controlsSites])]
      exact map_zero (join b)
    · funext k
      exact off_cut hv (j,.inl (.inr k)) (by simp [controlsSites])
  exact (congrArg (shear (signs L) kind w) hp).trans (shear_controls _ _ x)

theorem helperSites_shear (i : Fin n → Fin 56) (v : Mask.Label (Mask.portWidths (widths b) n))
    (hv : Mask.support (Mask.portWidths (widths b) n) v ⊆ helperSites i) (j : Fin n) :
    shear (signs L) kind w (pack b (fun k => v (j,k))) =
      graphWord L w (i j) (v (j,.inl (.inr (i j)))) := by
  let a : V b × V b := v (j,.inl (.inr (i j)))
  have hp : pack b (fun k => v (j,k)) = ((0,0),Pi.single (i j) a) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · funext k
      exact off_cut hv (j,.inl (.inl k)) (by simp [helperSites])
    · change join b (v (j,.inr ())) = 0
      rw [off_cut hv (j,.inr ()) (by simp [helperSites])]
      exact map_zero (join b)
    · funext k
      change v (j,.inl (.inr k)) = (Pi.single (i j) a : Help b) k
      by_cases hk : k = i j
      · subst k
        rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hk]
        exact off_cut hv (j,.inl (.inr k)) (by simp [helperSites, Ne.symm hk])
  unfold graphWord
  apply congrArg (shear (signs L) kind w)
  exact hp

end Noncomputability.Control
end

/- Noncomputability.ControlSpan -/
section
/-!
# Surjectivity and separation by the graph signs

Every route realizes any requested pair of outcomes. The second outcomes
of three routes read y, x and z respectively. Using the same three routes
in the complementary bases tests both halves of each control label.
-/
namespace Noncomputability.Graph
open RandomPair Survival Finset

variable {b : ℕ} (L : Fin 5 → Change (V b))

/-- Every displacement pair is realized by a triple of control outcomes. -/
theorem outputs_onto (r : Route) : Function.Surjective (outputs L r) := by
  rintro ⟨u,v⟩
  rcases r with a | i
  · by_cases h : a = 0
    · exact ⟨![u,v,0], by simp [outputs,h]⟩
    · exact ⟨![v,u,0], by simp [outputs,h]⟩
  · exact ⟨![u,0,v], by simp [outputs]⟩

private def observed (basis : Fin 3 → Bool) (c : Ctrl b) (j : Fin 3) : V b :=
  if basis j then (c j).1 else (c j).2

/-- Each basis choice sees exactly the displacement opposite to its sign. -/
private theorem observe (basis : Fin 3 → Bool) (r : Route) (a : V b × V b) (c : Ctrl b) :
    ctrlForm (signs L (Pi.single (helperIndex.symm (basis,r)) a)) c =
      ctrlForm (signs L (Pi.single (helperIndex.symm (basis,r)) a))
        (probe basis (observed basis c)) := by
  rw [signs_single, ctrlForm, ctrlForm]
  refine sum_congr rfl fun j _ => ?_
  cases h : basis j <;> simp [helperLabel, h, pair, probe, observed, dot]

/-- Only the identity control label commutes with all graph factors. -/
theorem control_separated (c : Ctrl b)
    (h : ∀ i a, ctrlForm (signs L (Pi.single i a)) c = 0) : c = 0 := by
  have vanishes (basis : Fin 3 → Bool) : observed basis c = 0 := by
    have out (r : Route) : (outputs L r (observed basis c)).2 = 0 := by
      apply dot_ext
      intro t
      have eq := h (helperIndex.symm (basis,r)) (t,0)
      rw [observe L basis r, signs_at] at eq
      rw [dot_symm]
      simpa [dot] using eq
    funext j
    fin_cases j
    · simpa [outputs] using out (.inl 1)
    · simpa [outputs] using out (.inl 0)
    · simpa [outputs] using out (.inr 0)
  funext j
  apply Prod.ext
  · simpa [observed] using congrFun (vanishes (fun _ => true)) j
  · simpa [observed] using congrFun (vanishes (fun _ => false)) j

end Noncomputability.Graph
end

/- Noncomputability.GraphDetection -/
section
/-! # Detection and diagonality of a single helper's control sign -/

namespace Noncomputability.Graph
open RandomPair Survival Finset

/-- A helper label whose control sign pairs trivially with every control
displacement must itself be zero. Each route covers all output pairs. -/
theorem graph_detect {b : ℕ} (L : Fin 5 → Change (V b)) (i : Fin 56) (a : V b × V b)
    (h : ∀ c : Ctrl b, ctrlForm (signs L (Pi.single i a)) c = 0) : a = 0 := by
  have vanishes (u v : V b) : dot a.2 u + dot a.1 v = 0 := by
    obtain ⟨z,hz⟩ := outputs_onto L (helperIndex i).2 (u,v)
    have eq := h (probe (helperIndex i).1 z)
    rw [signs_pair, hz] at eq
    exact eq
  apply Prod.ext
  · apply dot_ext
    intro x
    simpa [dot] using vanishes 0 x
  · apply dot_ext
    intro x
    simpa [dot] using vanishes x 0

/-- A control displacement diagonal in the helper's chosen bases commutes
with its sign. This holds for every helper label. -/
theorem graph_diagonal {b : ℕ} (L : Fin 5 → Change (V b)) (i : Fin 56) (a : V b × V b)
    (c : Ctrl b) (hc : ∀ j, if (helperIndex i).1 j then (c j).1 = 0 else (c j).2 = 0) :
    ctrlForm (signs L (Pi.single i a)) c = 0 := by
  rw [signs_single, ctrlForm]
  refine sum_eq_zero fun j _ => ?_
  have hj := hc j
  cases e : (helperIndex i).1 j <;> simp [e] at hj <;> simp [helperLabel, pair, e, hj, dot]

end Noncomputability.Graph
end


