-- Prove2me | Definitions.hex_d6.hex_ea.Def_NCEntropy40
-- name    : NCEntropy40
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:24:52.794309+00:00
-- url     : https://prove2.me/theorems/d6eaa5fc-b7ab-5c95-b983-9674a9b23269
-- title:
--   A computable baseline and entropy bounds uniform in length
-- statement:
--   The finite graph determines the entropy of its flags and the mean comparison loss for the identity matching. These give a computable baseline for minimum output entropy. Once the register identities hold, the Bell and converse bounds compare that entropy with the rejection rate of the permutation test up to an error independent of blocklength. The same comparison passes to the regularized entropy.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.ExtraBits, Noncomputability.EffectiveStage, Noncomputability.MeanCopies, Noncomputability.FiberBits.

import Definitions.hex_e1.hex_bf.Def_NCEntropy39
import Mathlib.Data.Fin.SuccPred

/- Noncomputability.ExtraBits -/
section
/-! # Counting the independent mask flags and coding their entropy -/

namespace Noncomputability
open Sampling.Pivot.ReportDraw
open scoped Classical
set_option synthInstance.maxSize 8192

theorem Mask.changeCard_rec : Primrec (fun b => Fintype.card (Mask.Change b)) := by
  exact (Layout.rank_equiv (F := Mask.Change)
    (Binary.pow_rec.comp (Primrec.const 2) (Layout.bits_rec .id)) Layout.validBlock
    (Layout.validBlock_rec Primrec.fst Primrec.snd) Layout.blockEquiv).1

theorem Graph.flagCard_rec :
    Primrec (fun b => Fintype.card (Mask.Flag (Graph.widths b))) := by
  exact Layout.flag_tables.1

theorem Sampling.Pivot.ReportDraw.extraCard_rec :
    Primrec (fun b => Fintype.card (Extra b 1)) := by
  refine (Primrec.nat_mul.comp (Primrec.const 3) Graph.flagCard_rec).of_eq ?_
  intro b
  simp only [Extra, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_one]

theorem LogNamed.extraBits {α : Type} [Primcodable α] {b : α → ℕ} (hb : Computable b) :
    LogNamed fun a => Control.bits (extraMass : Extra (b a) 1 → ℝ) := by
  have size := extraCard_rec.to_comp.comp hb
  have pos (a : α) : 1 ≤ Fintype.card (Extra (b a) 1) :=
    Fintype.card_pos_iff.mpr ⟨fun _ => (0, fun _ => LinearEquiv.refl _ _)⟩
  have weight := (Named.invNat size pos).comp (Computable.fst (β := ℕ))
  refine LogNamed.codedBits (I := fun a => Extra (b a) 1) (p := fun _ => extraMass)
    size weight ?_ (fun _ i => extra_nonneg i)
  intro a
  refine ⟨(Fintype.equivFin _).symm, fun i => ?_⟩
  simp only [Extra, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, pow_one,
    extraMass, Fin.prod_univ_one, Mask.weight, Nat.cast_mul, Nat.cast_ofNat,
    one_div, mul_inv]

end Noncomputability
end

/- Noncomputability.EffectiveStage -/
section
/-! # Coding the entropy of a stage directly from its finite graph -/

namespace Noncomputability
open Control Survival Sharing Switching Sampling Sampling.Pivot Sampling.Pivot.BellDraw
open Sampling.Pivot.ReportDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 4800000

variable {α : Type} [Primcodable α] {k Δ b : α → ℕ} {p : α → ℝ}
  (g : ∀ x, OfferGraph (k x) (Δ x))
  {edge : (α × ℕ) × ℕ → Bool} {site : α × ℕ → Bool}

theorem site_card_comp (hk : Computable k) (hs : Computable site)
    (sites : ∀ x (i : Fin (k x)), site (x,i.val) = true ↔ i ∈ (g x).S) :
    Computable fun x => (g x).S.card := by
  let f (x : α) (i : ℕ) := if site (x,i) then (1 : ℕ) else 0
  have hf : Computable₂ f := by
    refine (Computable.cond hs (Computable.const 1) (Computable.const 0)).of_eq ?_
    intro z
    simp [f, Bool.cond_eq_ite]
  have sum : Computable fun x => ∑ i : Fin (k x), f x i.val := by
    refine (Computable.nat_rec (σ := ℕ) (h := fun a z => z.2 + f a z.1) hk
      (Computable.const 0) (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq ?_
    intro x
    induction k x with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      exact congrArg (· + f x n) ih
  refine sum.of_eq fun x => ?_
  simp only [f,sites]
  rw [← sum_filter]
  simp

theorem LogNamed.flagCost (hk : Computable k) (hb : Computable b) (hp : Named p)
    (he : Computable edge) (hs : Computable site)
    (edges : ∀ x (i j : Fin (k x)), edge ((x,i.val),j.val) = true ↔ (i,j) ∈ (g x).H)
    (sites : ∀ x (i : Fin (k x)), site (x,i.val) = true ↔ i ∈ (g x).S) :
    LogNamed fun x => ReportDraw.flagCost (b x) (g x) (p x) := by
  obtain ⟨w,hw,rate⟩ := Named.offerRates g he hs edges sites hp
  obtain ⟨t,ht,share⟩ := Named.typeShare hk
  obtain ⟨c,hc,check⟩ := Named.checkRates g hs sites hp hk
  have R : Named (fun z : (α × ℕ) × ℕ => w ((z.1.1,z.2),z.1.2)) :=
    hw.comp (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
      (Computable.snd.comp Computable.fst))
  have zero : Named (fun _ : α × ℕ => (0:ℝ)) := by simpa using Named.const (α := α × ℕ) 0
  have four : Named (fun _ : α × ℕ => (4:ℝ)/5) := by
    simpa using Named.ratConst (α := α × ℕ) (4/5)
  have pp : Named (fun z : α × ℕ => p z.1) := hp.comp Computable.fst
  have raw := Named.rawRate pp
  have left := LogNamed.finSum hk (LogNamed.seedBits (hk.comp Computable.fst)
    (hb.comp Computable.fst) four raw raw ht (pp.pow 3) hw)
  have right := LogNamed.finSum hk (LogNamed.seedBits (hk.comp Computable.fst)
    (hb.comp Computable.fst) zero pp zero ht (pp.pow 3) R)
  have one : Named (fun _ : α × ℕ => (1:ℝ)) := by simpa using Named.const (α := α × ℕ) 1
  have coin := LogNamed.finSum hk (LogNamed.signedBits
    (p := fun z (u : Bool) => if u then c z else 1 - c z)
    (fun u => by cases u; exact one.sub hc; exact hc))
  convert (((left.add right).add coin).add (LogNamed.keepBits hk hp)) using 1
  funext x
  rw [ReportDraw.flagCost, one_use_bits]
  simp only [share,rate,check]
  rfl

theorem LogNamed.stageValue (hk : Computable k) (hb : Computable b) (hp : Named p)
    (pos : ∀ x, p x ∈ Set.Icc (0:ℝ) 1)
    (he : Computable edge) (hs : Computable site)
    (edges : ∀ x (i j : Fin (k x)), edge ((x,i.val),j.val) = true ↔ (i,j) ∈ (g x).H)
    (sites : ∀ x (i : Fin (k x)), site (x,i.val) = true ↔ i ∈ (g x).S) :
    LogNamed fun x => ReportDraw.stageValue (b x) (g x) (p x) := by
  have flags := LogNamed.flagCost g hk hb hp he hs edges sites
  have extra := (LogNamed.drawLoss hp pos b).add (LogNamed.extraBits hb)
  have prep := Named.preliminaryTotal hk hb hp
  exact (flags.add (extra.weight (Named.nat hk))).add prep.logNamed

end Noncomputability
end

/- Noncomputability.MeanCopies -/
section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

theorem mean_copies {k Δ b : ℕ} {D : Type} [Fintype D]
    (g : OfferGraph k Δ) (A : ArraySource D b k) (p : ℝ) (t : Fin k → ℝ) (h : Tables 2 k) :
    (g.test A p t).meanLoss 1 =
      ∑ z : Flags k, (g.test A p t).flagMass z *
        ((copyBits (copyReports 1 (fun i => width (z.1 i)) (fun i => width (z.2 i)) h) -
          copyBits (copyAfter 1 (fun i => width (z.1 i)) (fun i => width (z.2 i)) h
            (g.ordinary z))) / 2) := by
  unfold Test.meanLoss
  refine sum_congr rfl fun z _ => ?_
  by_cases zero : (g.test A p t).flagMass z = 0
  · rw [zero, zero_mul, zero_mul]
  have binary : ∀ j, width (z.2 j) ≠ some false := by
    intro j bad
    have hj : z.2 j = .inl (some false) := by
      generalize z.2 j = a at bad ⊢
      cases a with
      | inl w => exact congrArg Sum.inl bad
      | inr _ => cases bad
    apply zero
    unfold Test.flagMass
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ j)
    rw [hj]
    rfl
  have nominated : ∀ e ∈ g.ordinary z,
      z.1 e.1 = .inr e.2 ∧ z.2 e.2 = .inr e.1 :=
    fun _ he => (mem_filter.mp he).2
  have simple : Simple (g.ordinary z) := by
    constructor
    · intro e he f hf eq
      refine Prod.ext eq ?_
      have h₁ := (nominated e he).1
      rw [eq] at h₁
      exact Sum.inr.inj (h₁.symm.trans (nominated f hf).1)
    · intro e he f hf eq
      refine Prod.ext ?_ eq
      have h₂ := (nominated e he).2
      rw [eq] at h₂
      exact Sum.inr.inj (h₂.symm.trans (nominated f hf).2)
  have full : ∀ e ∈ g.ordinary z,
      width (z.1 e.1) = some true ∧ width (z.2 e.2) = some true := by
    intro e he
    rw [(nominated e he).1, (nominated e he).2]
    exact ⟨rfl, rfl⟩
  congr 1
  rw [copy_graph_loss (dvd_refl 2) 1 (fun i => width (z.1 i))
    (fun i => width (z.2 i)) binary h (g.ordinary z) simple full]
  change graphLoss 1 (fun i => width (z.1 i)) (fun i => width (z.2 i)) (g.ordinary z) = _
  push_cast
  ring

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.FiberBits -/
section
/-! # Entropy from deciding equality of observations -/

namespace Noncomputability
open Finset

/-- Share the entropy contribution of each observed value equally among
its preimages. Empty fibers contribute zero. -/
theorem Control.bits_fibers {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y]
    (p : I → ℝ) (f : I → Y) :
    Control.bits (Control.law p f) =
      -∑ i, QIT.xlog2 (Control.law p f (f i)) /
        (∑ j, if f i = f j then (1:ℝ) else 0) := by
  let count (y : Y) := ∑ j, if y = f j then (1:ℝ) else 0
  let term (y : Y) := QIT.xlog2 (Control.law p f y) / count y
  have fiber (y : Y) : QIT.xlog2 (Control.law p f y) = count y * term y := by
    by_cases h : y ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      have pos : 0 < count (f i) := sum_pos' (fun _ _ => by split <;> norm_num)
        ⟨i, mem_univ _, by simp⟩
      exact (mul_div_cancel₀ _ pos.ne').symm
    · have miss (j : I) : f j ≠ y := fun eq => h ⟨j,eq⟩
      simp [term, Control.law, miss, QIT.xlog2]
  change -(∑ y, QIT.xlog2 (Control.law p f y)) = -∑ i, term (f i)
  simp_rw [fiber]
  simp only [count, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

/-- The output alphabet need not have a computable numbering. -/
theorem LogNamed.fiberBits {α : Type} [Primcodable α] {I Y : α → Type}
    [∀ a, Fintype (I a)] [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
    (f : ∀ a, I a → Y a) {n : α → ℕ} (hn : Computable n)
    (e : ∀ a, Fin (n a) ≃ I a) {same : (α × ℕ) × ℕ → Bool} (hs : Computable same)
    (test : ∀ a (i j : Fin (n a)), same ((a,i.val),j.val) = true ↔ f a (e a i) = f a (e a j)) :
    LogNamed fun a =>
      Control.bits (Control.law (fun _ : I a => (Fintype.card (I a) : ℝ)⁻¹) (f a)) := by
  let count (z : α × ℕ) :=
    ∑ j : Fin (n z.1), if same (z,j.val) then (1:ℝ) else 0
  have one : Named (fun _ : (α × ℕ) × ℕ => (1:ℝ)) := by simpa using Named.const 1
  have zero : Named (fun _ : (α × ℕ) × ℕ => (0:ℝ)) := by simpa using Named.const 0
  have hc : Named count :=
    Named.finSum (hn.comp Computable.fst) (Named.cond hs one zero)
  have prob := hc.div (Named.nat (hn.comp Computable.fst))
  have result := (LogNamed.finSum hn (prob.signedXlog.weight hc.inv)).neg
  convert result using 1
  funext a
  rw [Control.bits_fibers]
  congr 1
  refine Eq.trans (Equiv.sum_comp (e a) _).symm ?_
  refine sum_congr rfl fun i _ => ?_
  have number : count (a,i.val) =
      ∑ j : I a, if f a (e a i) = f a j then (1:ℝ) else 0 := by
    rw [← (e a).sum_comp (fun j => if f a (e a i) = f a j then (1:ℝ) else 0)]
    exact sum_congr rfl fun j _ => if_congr (test a i j) rfl rfl
  have size : Fintype.card (I a) = n a :=
    (Fintype.card_congr (e a).symm).trans (Fintype.card_fin _)
  have mass : Control.law (fun _ : I a => (Fintype.card (I a) : ℝ)⁻¹) (f a) (f a (e a i)) =
      count (a,i.val) / n a := by
    rw [number, size, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [ite_mul, one_mul, zero_mul]
    exact if_congr eq_comm rfl rfl
  rw [mass, ← number, div_eq_inv_mul]

end Noncomputability
end

/- Noncomputability.FiniteTests -/
section
/-! # Bounded tests for the retained widths -/

namespace Noncomputability
open Control Survival Sampling Sampling.Nomination
open scoped Classical
variable {α : Type} [Primcodable α] {n : α → ℕ}

theorem finiteAll {q : α × ℕ → Bool} (hn : Computable n) (hq : Computable q) :
    Computable fun x => decide (∀ i : Fin (n x), q (x,i.val) = true) := by
  refine (Computable.nat_rec (σ := Bool) (h := fun x z => z.2 && q (x,z.1))
    hn (Computable.const true) (Primrec.and.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hq.comp (Computable.fst.pair (Computable.fst.comp Computable.snd)))).to₂).of_eq ?_
  intro x
  induction n x with
  | zero => simp
  | succ m ih =>
    refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_eq,Fin.forall_fin_succ']
    change (Nat.rec (motive := fun _ => Bool) true (fun j t => t && q (x,j)) m &&
      q (x,m)) = true ↔ _
    rw [ih]
    simp

theorem finiteAny {q : α × ℕ → Bool} (hn : Computable n) (hq : Computable q) :
    Computable fun x => decide (∃ i : Fin (n x), q (x,i.val) = true) := by
  have notAll := finiteAll hn (Primrec.not.to_comp.comp hq)
  refine (Primrec.not.to_comp.comp notAll).of_eq ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

theorem postCodes (hn : Computable n) (a c : ∀ x, Widths (n x))
    {l r : α × ℕ → ℕ} (hl : Computable l) (hr : Computable r)
    (left : ∀ x (i : Fin (n x)), (l (x,i.val) = 0 ↔ a x i = none) ∧
      (l (x,i.val) = 1 ↔ a x i = some false))
    (right : ∀ x (i : Fin (n x)), (r (x,i.val) = 0 ↔ c x i = none) ∧
      (r (x,i.val) = 1 ↔ c x i = some false))
    (E : ∀ x, Finset (Fin (n x) × Fin (n x)))
    {edge : (α × ℕ) × ℕ → Bool} (he : Computable edge)
    (edges : ∀ x (i j : Fin (n x)), edge ((x,i.val),j.val) = true ↔ (i,j) ∈ E x) :
    ∃ l' r' : α × ℕ → ℕ, Computable l' ∧ Computable r' ∧
      (∀ x (i : Fin (n x)), (l' (x,i.val) = 0 ↔ post (a x) ((E x).image Prod.fst) i = none) ∧
        (l' (x,i.val) = 1 ↔ post (a x) ((E x).image Prod.fst) i = some false)) ∧
      (∀ x (i : Fin (n x)), (r' (x,i.val) = 0 ↔ post (c x) ((E x).image Prod.snd) i = none) ∧
        (r' (x,i.val) = 1 ↔ post (c x) ((E x).image Prod.snd) i = some false)) := by
  let inc (z : α × ℕ) := decide (∃ j : Fin (n z.1), edge (z,j.val) = true)
  let out (z : α × ℕ) := decide (∃ i : Fin (n z.1), edge ((z.1,i.val),z.2) = true)
  have hi : Computable inc := finiteAny (hn.comp Computable.fst) he
  have rev : Computable (fun z : (α × ℕ) × ℕ => edge ((z.1.1,z.2),z.1.2)) :=
    he.comp (((Computable.fst.comp Computable.fst).pair Computable.snd).pair
      (Computable.snd.comp Computable.fst))
  have ho : Computable out := finiteAny (hn.comp Computable.fst) rev
  refine ⟨_,_,Computable.cond hi (Computable.const 0) hl,
    Computable.cond ho (Computable.const 0) hr,?_,?_⟩
  · intro x i
    have hit : inc (x,i.val) = true ↔ i ∈ (E x).image Prod.fst := by
      simp [inc,edges,Finset.mem_image,Prod.exists]
    simp only [Bool.cond_eq_ite,hit,post]
    split
    · simp
    · exact left x i
  · intro x i
    have hit : out (x,i.val) = true ↔ i ∈ (E x).image Prod.snd := by
      simp [out,edges,Finset.mem_image,Prod.exists]
    simp only [Bool.cond_eq_ite,hit,post]
    split
    · simp
    · exact right x i

end Noncomputability
end

/- Noncomputability.CopyBitsEffective -/
section
/-! # Effective entropy of the two-bit copy observations -/

namespace Noncomputability
open Control Survival Sharing Switching Sampling Sampling.Nomination Sampling.Pivot
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {α : Type} [Primcodable α] {n : α → ℕ}

/-- Test two numbered arrays for equal outputs. Only the inputs require codes. -/
private def Tested {Y : α → Type} (n : α → ℕ) (f : ∀ x, Rows 2 (n x) → Y x) : Prop :=
  ∃ same : (α × ℕ) × ℕ → Bool, Computable same ∧
    ∀ x (i j : Fin (2^(2*n x))), same ((x,i.val),j.val) = true ↔
      f x ((Binary.rowsEquiv 2 (n x)).symm i) = f x ((Binary.rowsEquiv 2 (n x)).symm j)

private theorem Tested.pair {Y Z : α → Type} {f : ∀ x, Rows 2 (n x) → Y x}
    {g : ∀ x, Rows 2 (n x) → Z x} (hf : Tested n f) (hg : Tested n g) :
    Tested n (fun x u => (f x u, g x u)) := by
  obtain ⟨t,ht,et⟩ := hf
  obtain ⟨s,hs,es⟩ := hg
  refine ⟨_, Primrec.and.to_comp.comp ht hs, ?_⟩
  intro x i j
  simp only [Bool.and_eq_true, et, es, Prod.mk.injEq]

private theorem Tested.entropy {Y : α → Type} [∀ x, Fintype (Y x)] [∀ x, DecidableEq (Y x)]
    {f : ∀ x, Rows 2 (n x) → Y x} (hf : Tested n f) (hn : Computable n) :
    LogNamed fun x => copyBits (f x) := by
  obtain ⟨t,ht,et⟩ := hf
  exact LogNamed.fiberBits f (Binary.pow_rec.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) hn))
    (fun x => (Binary.rowsEquiv 2 (n x)).symm) ht et

private abbrev Digit := Fin (2^2)

private def entry (z i : ℕ) : Digit :=
  ⟨Binary.row 2 z i, Nat.mod_lt _ (by decide)⟩

private theorem entry_rec : Primrec₂ entry :=
  Primrec.fin_val_iff.mp (Binary.row_rec (Primrec.const 2) Primrec.fst Primrec.snd)

private theorem entry_ok {m : ℕ} (u : Fin (2^(2*m))) (i : Fin m) :
    (Binary.wordEquiv 2).symm (entry u.val i.val) = (Binary.rowsEquiv 2 m).symm u i := by
  apply (Binary.wordEquiv 2).injective
  rw [Equiv.apply_symm_apply]
  exact Fin.ext (Binary.row_symm u i).symm

private def widthOf (w : ℕ) : Option Bool :=
  if w = 0 then none else if w = 1 then some false else some true

open Primrec in
private theorem width_rec : Primrec widthOf :=
  Primrec.ite (Primrec.eq.comp .id (const 0)) (const none)
    (Primrec.ite (Primrec.eq.comp .id (const 1)) (const (some false)) (const (some true)))

open Computable in
private theorem message_test (hn : Computable n) (a : ∀ x, Widths (n x)) (h : Hash 2)
    {l : α × ℕ → ℕ} (hl : Computable l)
    (left : ∀ x (i : Fin (n x)), (l (x,i.val) = 0 ↔ a x i = none) ∧
      (l (x,i.val) = 1 ↔ a x i = some false)) :
    Tested n (fun x => message (draws (a x) (fun _ => h))) := by
  have width (x) (i : Fin (n x)) : widthOf (l (x,i.val)) = a x i := by
    simp only [widthOf, (left x i).1, (left x i).2]
    rcases a x i with _|(_|_) <;> rfl
  let tab (z : Option Bool × Digit × Digit) :=
    decide (readWord z.1 h ((Binary.wordEquiv 2).symm z.2.1) =
      readWord z.1 h ((Binary.wordEquiv 2).symm z.2.2))
  have len : Computable (fun z : (α × ℕ) × ℕ => n z.1.1) := hn.comp (fst.comp fst)
  have w : Computable (fun z : ((α × ℕ) × ℕ) × ℕ => widthOf (l (z.1.1.1,z.2))) :=
    width_rec.to_comp.comp (hl.comp ((fst.comp (fst.comp fst)).pair snd))
  have p := entry_rec.to_comp.comp (α := ((α × ℕ) × ℕ) × ℕ) (snd.comp (fst.comp fst)) snd
  have q := entry_rec.to_comp.comp (α := ((α × ℕ) × ℕ) × ℕ) (snd.comp fst) snd
  refine ⟨_, finiteAll len ((Primrec.dom_finite tab).to_comp.comp (w.pair (p.pair q))), ?_⟩
  intro x i j
  rw [decide_eq_true_eq, funext_iff]
  refine forall_congr' fun k => ?_
  simp only [tab, width, entry_ok, decide_eq_true_eq]
  rfl

open Computable in
private theorem diffs_test (hn : Computable n) (E : ∀ x, Edges (n x))
    {edge : (α × ℕ) × ℕ → Bool} (he : Computable edge)
    (edges : ∀ x (i j : Fin (n x)), edge ((x,i.val),j.val) = true ↔ (i,j) ∈ E x) :
    Tested n (fun x u => diffs (E x) u u) := by
  let read (b : Bool) (z : Digit × Digit) :=
    if b then (Binary.wordEquiv 2).symm z.1 - (Binary.wordEquiv 2).symm z.2 else 0
  let tab (z : Bool × (Digit × Digit) × Digit × Digit) :=
    decide (read z.1 z.2.1 = read z.1 z.2.2)
  have len : Computable (fun z : (α × ℕ) × ℕ => n z.1.1) := hn.comp (fst.comp fst)
  have flag : Computable (fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ => edge ((z.1.1.1.1,z.1.2),z.2)) :=
    he.comp (((fst.comp (fst.comp (fst.comp fst))).pair (snd.comp fst)).pair snd)
  have cell {v : ((α × ℕ) × ℕ) → ℕ} (hv : Computable v) :
      Computable (fun z : (((α × ℕ) × ℕ) × ℕ) × ℕ =>
        (entry (v z.1.1) z.1.2, entry (v z.1.1) z.2)) :=
    (entry_rec.to_comp.comp (hv.comp (fst.comp fst)) (snd.comp fst)).pair
      (entry_rec.to_comp.comp (hv.comp (fst.comp fst)) snd)
  refine ⟨_, finiteAll len (finiteAll (len.comp fst)
    ((Primrec.dom_finite tab).to_comp.comp (flag.pair ((cell (snd.comp fst)).pair (cell snd))))), ?_⟩
  intro x i j
  simp only [decide_eq_true_eq, funext_iff, Prod.forall, tab, read, edges, entry_ok, diffs]

theorem LogNamed.copyReportsBits (hn : Computable n) (a c : ∀ x, Widths (n x)) (h : Hash 2)
    {l r : α × ℕ → ℕ} (hl : Computable l) (hr : Computable r)
    (left : ∀ x (i : Fin (n x)), (l (x,i.val) = 0 ↔ a x i = none) ∧
      (l (x,i.val) = 1 ↔ a x i = some false))
    (right : ∀ x (i : Fin (n x)), (r (x,i.val) = 0 ↔ c x i = none) ∧
      (r (x,i.val) = 1 ↔ c x i = some false)) :
    LogNamed fun x => copyBits (copyReports 1 (a x) (c x) ((fun _ => h), (fun _ => h))) := by
  exact ((message_test hn a h hl left).pair (message_test hn c h hr right)).entropy hn

theorem LogNamed.copyAfterBits (hn : Computable n) (a c : ∀ x, Widths (n x)) (h : Hash 2)
    {l r : α × ℕ → ℕ} (hl : Computable l) (hr : Computable r)
    (left : ∀ x (i : Fin (n x)), (l (x,i.val) = 0 ↔ a x i = none) ∧
      (l (x,i.val) = 1 ↔ a x i = some false))
    (right : ∀ x (i : Fin (n x)), (r (x,i.val) = 0 ↔ c x i = none) ∧
      (r (x,i.val) = 1 ↔ c x i = some false))
    (E : ∀ x, Edges (n x)) {edge : (α × ℕ) × ℕ → Bool} (he : Computable edge)
    (edges : ∀ x (i j : Fin (n x)), edge ((x,i.val),j.val) = true ↔ (i,j) ∈ E x) :
    LogNamed fun x => copyBits (copyAfter 1 (a x) (c x) ((fun _ => h), (fun _ => h)) (E x)) := by
  obtain ⟨l',r',hl',hr',left',right'⟩ := postCodes hn a c hl hr left right E he edges
  have first := message_test hn _ h hl' left'
  have second := message_test hn _ h hr' right'
  exact ((diffs_test hn E he edges).pair (first.pair second)).entropy hn

end Noncomputability
end

/- Noncomputability.FlagEnumModel -/
section
/-! # Base n+3 coordinates for the two nomination lists -/

namespace Noncomputability.Sampling.Pivot.ReportDraw

def portCode {n : ℕ} : Nomination.Port n → ℕ
  | .inl none => 0
  | .inl (some false) => 1
  | .inl (some true) => 2
  | .inr i => i.val + 3

def flagCount (n : ℕ) := ((n+3)^n)*((n+3)^n)

def leftPort (n x i : ℕ) := Binary.digit (n+3) (x / (n+3)^n) i

def rightPort (n x i : ℕ) := Binary.digit (n+3) (x % (n+3)^n) i

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.FlagMass -/
section
/-! # Exact probabilities of numbered nomination flags -/

namespace Noncomputability
open Sampling Sampling.Pivot Sampling.Pivot.ReportDraw Sampling.Pivot.BellDraw
open Finset
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000

variable {α : Type} [Primcodable α]

private def fractionProduct (n : ℕ) (v : ℕ → Fraction) :=
  Nat.rec (motive := fun _ => Fraction) (1,0,0) (fun i x => x.times (v i)) n

private theorem fractionProduct_val (n : ℕ) (v : ℕ → Fraction) :
    (fractionProduct n v).val = ∏ i : Fin n, (v i.val).val := by
  induction n with
  | zero => simp [fractionProduct, Fraction.val_eq]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc,
      show fractionProduct (n+1) v = (fractionProduct n v).times (v n) from rfl,
      show ((fractionProduct n v).times (v n)).val =
        (fractionProduct n v).val * (v n).val from by
          simp only [Fraction.val, Fraction.rat_times, Rat.cast_mul], ih]
    rfl

theorem Named.finProd {n : α → ℕ} {u : α × ℕ → ℝ} (hn : Computable n) (hu : Named u) :
    Named fun a => ∏ i : Fin (n a), u (a,i.val) := by
  obtain ⟨v,hv,ev⟩ := hu
  have code : Computable fun a => fractionProduct (n a) (fun i => v (a,i)) := by
    open Computable in
      exact nat_rec (σ := Fraction) (h := fun a z => z.2.times (v (a,z.1)))
        hn (Computable.const (1,0,0))
        (Fraction.times_rec.to_comp.comp (snd.comp snd) (hv.comp (fst.pair (fst.comp snd)))).to₂
  refine ⟨_, code, fun a => ?_⟩
  rw [fractionProduct_val]
  exact prod_congr rfl fun i _ => ev (a,i.val)

/-- A single probability lookup. Agreement is required only at valid
port codes, even when the bound is zero. -/
theorem Named.portFactor {n : α → ℕ} (hn : Computable n) {θ e u : α → ℝ}
    (hθ : Named θ) (he : Named e) (hu : Named u)
    {w : α × ℕ → ℝ} (hw : Named w) {l : α → ℕ} (hl : Computable l) :
    ∃ f : α → ℝ, Named f ∧ ∀ a (z : Nomination.Port (n a)), l a = portCode z →
      f a = portMass (θ a) (e a) (u a) (fun i => w (a,i.val)) z := by
  have one : Named (fun _ : α => (1 : ℝ)) := by simpa using (Named.const (α := α) 1)
  have test (i : ℕ) : Computable (fun a => decide (l a = i)) :=
    (Primrec.eq (α := ℕ)).decide.to_comp.comp hl (Computable.const i)
  have index := Primrec.nat_sub.to_comp.comp hl (Computable.const 3)
  have nominee := hw.comp (Computable.id.pair index)
  have raw := (hθ.add he).sub (Named.finSum hn hw)
  have none := ((one.sub hθ).sub he).sub hu
  refine ⟨_, Named.cond (test 0) none (Named.cond (test 1) hu (Named.cond (test 2) raw nominee)), ?_⟩
  intro a z eq
  rcases z with (_ | (_ | _)) | i <;> simp [eq, portCode, portMass]

theorem Named.flagMass {k Δ : α → ℕ} (g : ∀ x, OfferGraph (k x) (Δ x))
    (hk : Computable k) {p : α → ℝ} (hp : Named p)
    {w : (α × ℕ) × ℕ → ℝ} (hw : Named w)
    (rate : ∀ x (i j : Fin (k x)), w ((x,i.val),j.val) = (g x).rate (p x ^ 5) i j)
    (z : ∀ x, Nomination.Flags (k x)) {l r : α × ℕ → ℕ} (hl : Computable l) (hr : Computable r)
    (labels : ∀ x (i : Fin (k x)), l (x,i.val) = portCode ((z x).1 i) ∧
      r (x,i.val) = portCode ((z x).2 i))
    {b : α → ℕ} {D : α → Type} [∀ x, Fintype (D x)]
    (A : ∀ x, ArraySource (D x) (b x) (k x)) :
    Named fun x => ((g x).test (A x) (p x) Sampling.typeShare).flagMass (z x) := by
  obtain ⟨t,ht,share⟩ := Named.typeShare hk
  have zero : Named (fun _ : α × ℕ => (0 : ℝ)) := by simpa using (Named.const (α := α × ℕ) 0)
  have one : Named (fun _ : α × ℕ => (1 : ℝ)) := by simpa using (Named.const (α := α × ℕ) 1)
  have θ : Named (fun _ : α × ℕ => (4 : ℝ)/5) := by
    simpa using Named.ratConst (α := α × ℕ) (4/5)
  have prob := hp.comp (Computable.fst (β := ℕ))
  have raw := prob.rawRate
  have keep := one.sub (ht.mul (prob.pow 3))
  have reverse : Computable (fun a : (α × ℕ) × ℕ => ((a.1.1,a.2),a.1.2)) :=
    ((Computable.fst.comp Computable.fst).pair Computable.snd).pair
      (Computable.snd.comp Computable.fst)
  obtain ⟨L,hL,left⟩ := Named.portFactor (hk.comp Computable.fst) θ (raw.mul keep) raw hw hl
  obtain ⟨R,hR,right⟩ := Named.portFactor (hk.comp Computable.fst) zero (prob.mul keep) zero
    (hw.comp reverse) hr
  convert (Named.finProd hk hL).mul (Named.finProd hk hR) using 1
  funext x
  symm
  unfold Test.flagMass
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
  · rw [left _ _ (labels x i).1,share x i]
    simp only [rate, OfferGraph.test, eligibleRate]
  · rw [right _ _ (labels x i).2,share x i]
    simp only [rate, OfferGraph.test, eligibleRate]

end Noncomputability
end

/- Noncomputability.FlagEnum -/
section
/-! # Effective enumeration of simultaneous nominations -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Nomination Primrec

theorem flagCount_rec : Primrec flagCount := by
  have size : Primrec fun n : ℕ => (n+3)^n :=
    Binary.pow_rec.comp (nat_add.comp .id (const 3)) .id
  exact nat_mul.comp size size

theorem leftPort_rec : Primrec fun z : (ℕ × ℕ) × ℕ => leftPort z.1.1 z.1.2 z.2 := by
  have base : Primrec fun z : (ℕ × ℕ) × ℕ => z.1.1 + 3 :=
    nat_add.comp (fst.comp fst) (const 3)
  exact Binary.digit_rec base (nat_div.comp (snd.comp fst)
    (Binary.pow_rec.comp base (fst.comp fst))) snd

theorem rightPort_rec : Primrec fun z : (ℕ × ℕ) × ℕ => rightPort z.1.1 z.1.2 z.2 := by
  have base : Primrec fun z : (ℕ × ℕ) × ℕ => z.1.1 + 3 :=
    nat_add.comp (fst.comp fst) (const 3)
  exact Binary.digit_rec base (nat_mod.comp (snd.comp fst)
    (Binary.pow_rec.comp base (fst.comp fst))) snd

private def portFin {n : ℕ} (x : Port n) : Fin (n+3) :=
  ⟨portCode x, by
    rcases x with (_ | (_ | _)) | i <;> simp only [portCode] <;> omega⟩

private noncomputable def portEquiv (n : ℕ) : Port n ≃ Fin (n+3) := by
  refine Equiv.ofBijective portFin ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro x y eq
    have h : portCode x = portCode y := congrArg Fin.val eq
    rcases x with (_ | (_ | _)) | i <;> rcases y with (_ | (_ | _)) | j <;>
      simp [portCode, Fin.val_inj] at h ⊢
    exact h
  · simp [Port, Nat.add_comm]

private noncomputable def listEquiv (n : ℕ) : (Fin n → Port n) ≃ Fin ((n+3)^n) :=
  (Equiv.piCongrRight (fun _ : Fin n => portEquiv n)).trans finFunctionFinEquiv

private theorem list_digit {n : ℕ} (v : Fin n → Port n) (i : Fin n) :
    Binary.digit (n+3) (listEquiv n v).val i.val = portCode (v i) :=
  Binary.digit_eq (fun j => portEquiv n (v j)) i

theorem flag_index (n : ℕ) :
    ∃ e : Fin (flagCount n) ≃ Flags n, ∀ (x : Fin (flagCount n)) (i : Fin n),
      leftPort n x.val i.val = portCode ((e x).1 i) ∧
      rightPort n x.val i.val = portCode ((e x).2 i) := by
  let f := listEquiv n
  let e : Flags n ≃ Fin (flagCount n) := (f.prodCongr f).trans finProdFinEquiv
  refine ⟨e.symm, fun x i => ?_⟩
  obtain ⟨z,rfl⟩ := e.surjective x
  have left : (e z).val / (n+3)^n = (f z.1).val :=
    congrArg (fun u => u.1.val) (finProdFinEquiv.symm_apply_apply (f z.1, f z.2))
  have right : (e z).val % (n+3)^n = (f z.2).val :=
    congrArg (fun u => u.2.val) (finProdFinEquiv.symm_apply_apply (f z.1, f z.2))
  rw [e.symm_apply_apply, leftPort, rightPort, left, right]
  exact ⟨list_digit z.1 i, list_digit z.2 i⟩

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.FlagSum -/
section
/-! # Effective summation over both nomination lists -/

namespace Noncomputability
open Control Sampling.Nomination Sampling.Pivot.ReportDraw

/-- It suffices to evaluate each summand given programs for the two
port labels. The graph size may vary with the external input. -/
theorem LogNamed.flagSum {α : Type} [Primcodable α] {k : α → ℕ}
    (hk : Computable k) (f : ∀ a, Flags (k a) → ℝ)
    (code : ∀ (z : ∀ x : α × ℕ, Flags (k x.1)) (l r : (α × ℕ) × ℕ → ℕ),
      Computable l → Computable r →
      (∀ x (i : Fin (k x.1)), l (x,i.val) = portCode ((z x).1 i) ∧
        r (x,i.val) = portCode ((z x).2 i)) → LogNamed (fun x => f x.1 (z x))) :
    LogNamed fun a => ∑ z, f a z := by
  choose e read using flag_index
  have size := flagCount_rec.to_comp.comp hk
  have pos (n : ℕ) : 0 < flagCount n := by unfold flagCount; positivity
  let index (x : α × ℕ) : Fin (flagCount (k x.1)) :=
    ⟨x.2 % flagCount (k x.1), Nat.mod_lt _ (pos _)⟩
  let z (x : α × ℕ) := e (k x.1) (index x)
  have idx : Computable fun x : α × ℕ => (index x).val :=
    Primrec.nat_mod.to_comp.comp Computable.snd (size.comp Computable.fst)
  have args : Computable fun t : (α × ℕ) × ℕ => ((k t.1.1,(index t.1).val),t.2) :=
    ((hk.comp (Computable.fst.comp Computable.fst)).pair
      (idx.comp Computable.fst)).pair Computable.snd
  have values := code z _ _ (leftPort_rec.to_comp.comp args) (rightPort_rec.to_comp.comp args)
    (fun x i => read _ (index x) i)
  convert LogNamed.finSum size values using 1
  funext a
  rw [← (e (k a)).sum_comp (f a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have exactIndex : index (a,i.val) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [z, exactIndex]

end Noncomputability
end

/- Noncomputability.EffectiveLoss -/
section
/-! # Computing the exact logarithmic expression for the identity loss -/

namespace Noncomputability
open Control Sharing Survival Switching Sampling Sampling.Nomination Sampling.Pivot
open Sampling.Pivot.ReportDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {α : Type} [Primcodable α] {k Δ : α → ℕ}
  (g : ∀ x, OfferGraph (k x) (Δ x))
  {edge : (α × ℕ) × ℕ → Bool} {site : α × ℕ → Bool}

theorem ordinary_codes (he : Computable edge)
    (edges : ∀ x (i j : Fin (k x)), edge ((x,i.val),j.val) = true ↔ (i,j) ∈ (g x).H)
    (z : ∀ x, Flags (k x)) {l r : α × ℕ → ℕ} (hl : Computable l) (hr : Computable r)
    (labels : ∀ x (i : Fin (k x)), l (x,i.val) = portCode ((z x).1 i) ∧
      r (x,i.val) = portCode ((z x).2 i)) :
    ∃ act : (α × ℕ) × ℕ → Bool, Computable act ∧
      ∀ x (i j : Fin (k x)), act ((x,i.val),j.val) = true ↔ (i,j) ∈ (g x).ordinary (z x) := by
  have L : Computable fun t : (α × ℕ) × ℕ => decide (l t.1 = t.2+3) :=
    Primrec.eq.decide.to_comp.comp (hl.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 3))
  have R : Computable fun t : (α × ℕ) × ℕ => decide (r (t.1.1,t.2) = t.1.2+3) :=
    Primrec.eq.decide.to_comp.comp
      (hr.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.fst) (Computable.const 3))
  have code {n} (a : Noncomputability.Sampling.Nomination.Port n) (j : Fin n) : portCode a = j.val + 3 ↔ a = .inr j := by
    rcases a with (_|(_|_))|i <;> simp [portCode,Fin.ext_iff]
  refine ⟨_,Primrec.and.to_comp.comp he (Primrec.and.to_comp.comp L R),?_⟩
  intro x i j
  simp only [Bool.and_eq_true,decide_eq_true_eq,(labels x i).1,(labels x j).2,code,
    OfferGraph.ordinary,mem_filter,edges]

/-- Neither the array source nor the choice of an endpoint in a path
is required as input to the algorithm. -/
theorem LogNamed.identityLoss (hk : Computable k) {p : α → ℝ} (hp : Named p)
    (he : Computable edge) (hs : Computable site)
    (edges : ∀ x (i j : Fin (k x)), edge ((x,i.val),j.val) = true ↔ (i,j) ∈ (g x).H)
    (sites : ∀ x (i : Fin (k x)), site (x,i.val) = true ↔ i ∈ (g x).S) :
    LogNamed fun x => Pivot.identityLoss (g x) (p x) := by
  obtain ⟨h⟩ := hash_nonempty 2
  choose A _ using fun x => paired_source (b := 2) (1 : Equiv.Perm (Fin (k x)))
  let H (x : α) : Tables 2 (k x) := (fun _ => h, fun _ => h)
  change LogNamed fun x => ((g x).test (A x) (p x) typeShare).meanLoss 1
  simp_rw [show ∀ x, ((g x).test (A x) (p x) typeShare).meanLoss 1 = _ from
    fun x => mean_copies (g x) (A x) (p x) typeShare (H x)]
  apply LogNamed.flagSum hk
  intro z l r hl hr labels
  let G (x : α × ℕ) := g x.1
  let adj (t : ((α × ℕ) × ℕ) × ℕ) := edge ((t.1.1.1,t.1.2),t.2)
  have he' : Computable adj :=
    he.comp (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd)
  obtain ⟨act,ha,active⟩ := ordinary_codes G he' (fun x => edges x.1) z hl hr labels
  have hk' : Computable (fun x : α × ℕ => k x.1) := hk.comp Computable.fst
  obtain ⟨w,hw,rate⟩ := Named.offerRates g he hs edges sites hp
  have hw' : Computable (fun t : ((α × ℕ) × ℕ) × ℕ => ((t.1.1.1,t.1.2),t.2)) :=
    ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd
  have mass := Named.flagMass G hk' (hp.comp Computable.fst) (hw.comp hw')
    (fun x => rate x.1) z hl hr labels (fun x => A x.1)
  have port {n} (v : Noncomputability.Sampling.Nomination.Port n) : (portCode v = 0 ↔ width v = none) ∧
      (portCode v = 1 ↔ width v = some false) := by
    rcases v with (_|(_|_))|i <;> simp [portCode,Noncomputability.Sampling.Nomination.width]
  let a (x : α × ℕ) (i : Fin (k x.1)) := width ((z x).1 i)
  let c (x : α × ℕ) (i : Fin (k x.1)) := width ((z x).2 i)
  have left (x) (i : Fin (k x.1)) :
      (l (x,i.val) = 0 ↔ a x i = none) ∧ (l (x,i.val) = 1 ↔ a x i = some false) := by
    rw [(labels x i).1]
    exact port _
  have right (x) (i : Fin (k x.1)) :
      (r (x,i.val) = 0 ↔ c x i = none) ∧ (r (x,i.val) = 1 ↔ c x i = some false) := by
    rw [(labels x i).2]
    exact port _
  have before := LogNamed.copyReportsBits hk' a c h hl hr left right
  have after := LogNamed.copyAfterBits hk' a c h hl hr left right
    (fun x => (G x).ordinary (z x)) ha active
  have half : Named (fun _ : α × ℕ => (2:ℝ)⁻¹) := by
    simpa using (Named.const (α := α × ℕ) 2).inv
  simp only [div_eq_inv_mul]
  exact ((before.sub after).weight half).weight mass

end Noncomputability
end

/- Noncomputability.GraphThreshold -/
section
/-! # Effective capacity thresholds from a finite graph description -/

namespace Noncomputability
open Nat.Partrec Sampling Sampling.Pivot PermutationTest
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

/-- A program for the finite graph and the two integer parameters
determines the threshold to arbitrary precision. -/
theorem ReadoutFamily.graph_threshold (d : ReadoutFamily) (T : Code → PermutationTest)
    (G : ∀ c, OfferGraph (d.k c) (d.Δ c))
    (hk : Computable d.k) (hΔ : Computable d.Δ) (hx : Computable d.x)
    {edge : (Code × ℕ) × ℕ → Bool} {site : Code × ℕ → Bool}
    (he : Computable edge) (hs : Computable site)
    (edges : ∀ c (i j : Fin (d.k c)), edge ((c,i.val),j.val) = true ↔ (i,j) ∈ (G c).H)
    (sites : ∀ c (i : Fin (d.k c)), site (c,i.val) = true ↔ i ∈ (G c).S)
    (card : ∀ c, (G c).S.card = (Repair.repSet (T c) (Canonical.representatives (T c))).card)
    {D : Stage → ℕ} (hD : Computable D) (rate : ∀ i, d.ξ i = replacementRate (D i))
    (base : ∀ i, d.u i = ReportDraw.stageValue (d.b i) (G i.1) (d.p i))
    (loss : ∀ i, d.F i = Pivot.identityLoss (G i.1) (d.p i)) :
    Effective (d.threshold T) := by
  have hb : Computable d.b :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Binary.pow_rec.to_comp.comp hx (Computable.const 40))
  have hp : Named d.p := Named.invNat hx d.scale
  have unit (i : Stage) : d.p i ∈ Set.Icc (0:ℝ) 1 := by
    have hi : (1:ℝ) ≤ d.x i := by exact_mod_cast d.scale i
    exact ⟨inv_nonneg.mpr (zero_le_one.trans hi),
      by simpa [ReadoutFamily.p] using one_div_le_one_div_of_le zero_lt_one hi⟩
  let g : ∀ i : Stage, OfferGraph (d.k i.1) (d.Δ i.1) := fun i => G i.1
  have he' : Computable fun z : (Stage × ℕ) × ℕ => edge ((z.1.1.1,z.1.2),z.2) :=
    he.comp (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd)
  have hs' : Computable fun z : Stage × ℕ => site (z.1.1,z.2) :=
    hs.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)
  have hc := (site_card_comp G hk hs sites).of_eq card
  refine d.effective_threshold T hk hΔ hx hc hD rate ?_ ?_
  · rw [funext base]
    exact LogNamed.stageValue g (hk.comp Computable.fst) hb hp unit he' hs'
      (fun i => edges i.1) (fun i => sites i.1)
  · rw [funext loss]
    exact LogNamed.identityLoss g (hk.comp Computable.fst) hp he' hs'
      (fun i => edges i.1) (fun i => sites i.1)

end Noncomputability
end

/- Noncomputability.EffectiveScale -/
section
/-! # The switch and nomination bounds at every stage -/

namespace Noncomputability.Sampling.Pivot
open Filter

theorem stageScale_rec : Primrec₂ stageScale := by
  exact Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const (20*(1+17090328))))
      (Primrec.nat_mul.comp (Primrec.const (10*2^60)) Primrec.fst)

theorem stageScale_bounds (k j : ℕ) :
    let x := stageScale k j
    let p := (x : ℝ)⁻¹
    1 ≤ x ∧ 0 < p ∧ p ≤ 1/(20*(1+17090328)) ∧ (k : ℝ)*p^5 ≤ rawRate p / 2 := by
  intro x p
  have base : 20*(1+17090328) ≤ x := by unfold x stageScale; omega
  have hx : 1 ≤ x := by omega
  have pos : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x from hx)
  have hp : 0 < p := inv_pos.mpr pos
  have small : p ≤ 1/(20*(1+17090328)) := by
    rw [one_div]
    exact (inv_le_inv₀ pos (by norm_num : (0:ℝ) < 20*(1+17090328))).2 (by exact_mod_cast base)
  refine ⟨hx, hp, small, ?_⟩
  have scale : 10*2^60*k ≤ x := Nat.le_add_left _ _
  have bound : (k : ℝ) * p ≤ 1/(10*2^60) := by
    unfold p
    rw [← div_eq_mul_inv, div_le_div_iff₀ pos (by norm_num), one_mul, mul_comm]
    exact_mod_cast scale
  have unit : p ≤ 1 := small.trans (by norm_num)
  calc
    (k : ℝ)*p^5 ≤ (k : ℝ)*p^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le unit (by decide : 2 ≤ 5)) (Nat.cast_nonneg _)
    _ = (k : ℝ) * p * p := by rw [pow_two, mul_assoc]
    _ ≤ 1/(10*2^60) * p := mul_le_mul_of_nonneg_right bound hp.le
    _ = rawRate p / 2 := by norm_num [rawRate]; ring

theorem stageScale_width (k j : ℕ) : 8 ≤ 2*(stageScale k j)^40 := by
  have hx : 4 ≤ stageScale k j := by unfold stageScale; omega
  have h := Nat.pow_le_pow_right (by omega : 0 < stageScale k j) (by decide : 1 ≤ 40)
  rw [pow_one] at h
  omega

theorem stageScale_tendsto (k : ℕ) :
    Tendsto (fun j => (stageScale k j : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun j : ℕ => (j : ℝ)) ?_ tendsto_natCast_atTop_atTop
  intro j
  exact Nat.cast_le.mpr (by unfold stageScale; omega)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.StageGraphs -/
section
/-! # Uniform graph data and threshold from the input test descriptions -/

namespace Noncomputability
open Nat.Partrec Filter Sampling Sampling.Pivot PermutationTest PermutationTest.Canonical
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

variable {T : Code → PermutationTest}

theorem stage_graphs (desc : DescribedTests T) : Nonempty (StageGraphs T) := by
  obtain ⟨s,hs,desc⟩ := desc
  choose G spec using fun c => Layout.Ports.indexed_stages (desc c)
  exact ⟨{
    k := fun c => Raw.size (s c)
    G := G
    reps := fun c => Option.map (Raw.index (s c)) ∘ representatives (T c)
    edge := fun z => Raw.edge ((s z.1.1,z.1.2),z.2)
    site := fun z => Raw.site (s z.1,z.2)
    reference := fun z => Raw.reference (s z.1,z.2)
    size_comp := Raw.size_rec.to_comp.comp hs
    edge_comp := Raw.edge_rec.to_comp.comp
      (((hs.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.fst)).pair Computable.snd)
    site_comp := Raw.site_rec.to_comp.comp ((hs.comp Computable.fst).pair Computable.snd)
    reference_comp := Raw.reference_rec.to_comp.comp
      ((hs.comp Computable.fst).pair Computable.snd)
    edges := fun c => (spec c).1
    sites := fun c => (spec c).2.1
    labels := fun c => Raw.indexed_reference (desc c)
    stages := fun c => (spec c).2.2 }⟩

theorem StageGraphs.scale_comp (a : StageGraphs T) : Computable a.scale := by
  exact stageScale_rec.to_comp.comp (a.size_comp.comp Computable.fst) Computable.snd

theorem StageGraphs.scale_bounds (a : StageGraphs T) (i : Stage) :
    let x := a.scale i
    let p := (x:ℝ)⁻¹
    1 ≤ x ∧ 0 < p ∧ p ≤ 1/(20*(1+17090328)) ∧
      (a.k i.1 : ℝ)*p^5 ≤ rawRate p / 2 := by
  exact stageScale_bounds (a.k i.1) i.2

theorem StageGraphs.growth (a : StageGraphs T) (c : Code) :
    Tendsto (fun j => (a.scale (c,j):ℝ)) atTop atTop := by
  exact stageScale_tendsto (a.k c)

/-- Once the dimension of the comparison output is computed, the
threshold is effective uniformly in the machine and stage. -/
theorem StageGraphs.effective (a : StageGraphs T)
    (N : Stage → Channel) {D : Stage → ℕ} (hD : Computable D)
    (pos : ∀ i, 1 ≤ a.scale i)
    (lim : ∀ c, Tendsto (fun j => (a.scale (c,j) : ℝ)) atTop atTop) :
    Effective ((a.readout N D pos lim).threshold T) := by
  exact (a.readout N D pos lim).graph_threshold T a.G a.size_comp a.size_comp
    a.scale_comp a.edge_comp a.site_comp a.edges a.sites (fun c => (a.stages c).2.2.1)
    hD (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

theorem graphs_and_threshold (desc : DescribedTests T) :
    ∃ (a : StageGraphs T) (pos : ∀ i, 1 ≤ a.scale i)
      (lim : ∀ c, Tendsto (fun j => (a.scale (c,j) : ℝ)) atTop atTop),
      Computable a.scale ∧ ∀ (N : Stage → Channel) (D : Stage → ℕ),
        Computable D → Effective ((a.readout N D pos lim).threshold T) := by
  obtain ⟨a⟩ := stage_graphs desc
  exact ⟨a,fun i => (a.scale_bounds i).1,a.growth,a.scale_comp,
    fun N _ hD => a.effective N hD (fun i => (a.scale_bounds i).1) a.growth⟩

end Noncomputability
end

/- Noncomputability.UniformReadout -/
section
/-! # Uniform lower bound for the minimum output entropy -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Filter Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo

/-- A single threshold works for every positive number of uses.
At fixed blocklength the optimization is over all mixed inputs on
the tensor power, by concavity of the output entropy. -/
theorem uniform_readout_lower (N : ℕ → Channel) (L : PermutationTest)
    (k Δ : ℕ) (hk : 0 < k) (x : ℕ → ℕ) (u F ξ : ℕ → ℝ)
    (hx : Tendsto (fun i => (x i:ℝ)) atTop atTop)
    (blocks : ∀ᶠ i in atTop, ∀ m (v : (N i).BlockInput m → ℂ)
      (hv : ∑ j, Complex.normSq (v j) = 1),
        Nonempty (ReadoutBlock L m k Δ (2*(x i)^40) (x i:ℝ)⁻¹ (u i) (F i) (ξ i)
          ((m+1:ℝ) * (N i).bits m (pureState v hv)))) :
    ∀ᶠ i in atTop, ∀ m,
      baseline k (2*(x i)^40) (x i:ℝ)⁻¹ (u i) (F i) (ξ i) +
        tau (x i) * (1-L.blockScore m) - lowerError k Δ ≤ (N i).h m := by
  filter_upwards [blocks, eventual_small_costs L k Δ hk _ hx,
    hx.eventually (eventually_ge_atTop 1)] with i block h hx1
  obtain ⟨width,scale⟩ := scale_parameters (x i) (by exact_mod_cast hx1)
  intro m
  apply ((N i).le_h_iff m _).mpr
  intro v hv
  obtain ⟨r⟩ := block m v hv
  have bound := r.lower h width
  rw [scale] at bound
  exact le_of_mul_le_mul_left bound (by positivity)

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BellEstimate -/
section
/-! From the zero-defect Bell entropy and replacement estimate to (19).
The collision allowance counts distinct representative types. -/

namespace Noncomputability
open PermutationTest Repair

/-- There is no lower cutoff on the scale in this elementary bound. -/
theorem collision_budget (x : ℕ) (hx : 1 ≤ x) :
    tau x ≤ (2 : ℝ) ^ (2 * x^40) := by
  unfold tau
  have h₁ : 2 * x^9 ≤ 2 * x^40 := Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right hx (by decide))
  have h₂ : 2 * x^40 < 2^(2 * x^40) := Nat.lt_pow_self (by decide : 1 < (2 : ℕ))
  exact_mod_cast h₁.trans h₂.le

/-- The hypothesis is the entropy estimate through replacement, for each
zero-defect input. B includes the two flag entropies. K accounts for
possible long components in the Bell input. -/
theorem bell_upper_of_replacement (T : PermutationTest) (N : Channel) (x : ℕ) (hx : 1 ≤ x)
    (B K : ℝ)
    (bell : ∀ n (σ : Canonical.Vertex T → Perm n),
      (Canonical.network T).D₂ σ = 0 → (Canonical.network T).D₃ σ = 0 →
        ∃ ρ, N.bits n ρ ≤ B + K + 1 + tau x *
          pairRejection T (Canonical.representatives T) σ (2^(2*x^40))) :
    BellUpper N T x (B + K + 1 + (repSet T (Canonical.representatives T)).card) := by
  intro n
  obtain ⟨σ,pair,tri,err⟩ := optimal_pair_rejection T n (2*x^40)
  obtain ⟨ρ,hρ⟩ := bell n σ pair tri
  refine ⟨ρ, hρ.trans ?_⟩
  let k : ℝ := (repSet T (Canonical.representatives T)).card
  have hτ : 0 ≤ tau x := by unfold tau; positivity
  have margin : tau x * (k / (2 : ℝ)^(2*x^40)) ≤ k := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm _ k]
    exact mul_le_mul_of_nonneg_left (collision_budget x hx) (by unfold k; positivity)
  unfold k at margin
  linarith only [margin, mul_le_mul_of_nonneg_left err hτ]

end Noncomputability
end

/- Noncomputability.BellBranches -/
section
/-! # Bell upper bound from the replacement branches -/

namespace Noncomputability
open PermutationTest Repair

/-- B is the baseline before adding the public replacement flags.
The replacement terms are obtained from the branches of each block. -/
theorem bell_upper_of_branches (T : PermutationTest) (N : Channel) (x : ℕ) (hx : 1 ≤ x)
    (B K ξ : ℝ)
    (bell : ∀ m (σ : Canonical.Vertex T → Perm m),
      (Canonical.network T).D₂ σ = 0 → (Canonical.network T).D₃ σ = 0 →
        ∃ ρ S₀, S₀ ≤ (m+1:ℝ) * (B+K) ∧
          Nonempty (Sampling.ReplacementBlock m ξ (tau x) S₀
            (Repair.pairRejection T (Canonical.representatives T) σ (2^(2*x^40)))
            ((m+1:ℝ) * N.bits m ρ))) :
    BellUpper N T x (B + (-(QIT.xlog2 ξ + QIT.xlog2 (1-ξ))) + K + 1 +
      (repSet T (Canonical.representatives T)).card) := by
  refine bell_upper_of_replacement T N x hx (B + (-(QIT.xlog2 ξ + QIT.xlog2 (1-ξ)))) K ?_
  intro m σ pair tri
  obtain ⟨ρ,S₀,start,⟨block⟩⟩ := bell m σ pair tri
  refine ⟨ρ, le_of_mul_le_mul_left ?_ (show 0 < (m+1:ℝ) by positivity)⟩
  linarith only [start, (abs_le.mp block.bound).2]

end Noncomputability
end

/- Noncomputability.ReadoutFamily -/
section
/-! # Two-sided entropy estimates uniform in blocklength -/

namespace Noncomputability
open Nat.Partrec Filter Sampling Sampling.Pivot PermutationTest
open Nonadditivity Entropy Channels StateEnsembles RegularizedHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace ReadoutFamily

/-- Equation (19). The reference value used for the search includes
the one-bit replacement error and the uniform-label collision cost. -/
theorem upper (d : ReadoutFamily) (T : Code → PermutationTest) (bell : d.Bell T)
    (i : Stage) : BellUpper (d.N i) (T i.1) (d.x i) (d.threshold T i) := by
  let A := d.u i - d.b i * (deletionMean (d.k i.1) (d.p i) + d.F i)
  have eq : d.threshold T i =
      A + (-(QIT.xlog2 (d.ξ i) + QIT.xlog2 (1-d.ξ i))) + d.tail i.1 + 1 +
        (Repair.repSet (T i.1) (Canonical.representatives (T i.1))).card := by
    unfold threshold B slack baseline A
    ring
  rw [eq]
  exact bell_upper_of_branches (T i.1) (d.N i) (d.x i) (d.scale i)
    A (d.tail i.1) (d.ξ i) (bell i)

/-- The estimate for every block input needs only the converse data. -/
theorem lower (d : ReadoutFamily) (T : Code → PermutationTest) (blocks : d.Blocks T)
    (c : Code) :
    ∀ᶠ j in atTop, ∀ m, d.B (c,j) + tau (d.x (c,j)) * (1 - (T c).blockScore m) -
      lowerError (d.k c) (d.Δ c) ≤ (d.N (c,j)).h m :=
  uniform_readout_lower (fun j => d.N (c,j)) (T c) (d.k c) (d.Δ c) (d.types c)
    (fun j => d.x (c,j)) (fun j => d.u (c,j)) (fun j => d.F (c,j))
    (fun j => d.ξ (c,j)) (d.growth c) (blocks c)

/-- Equation (21) with both error constants specified. -/
theorem uniform_entropy (d : ReadoutFamily) (T : Code → PermutationTest) (bell : d.Bell T)
    (blocks : d.Blocks T) (c : Code) :
    ∀ᶠ j in atTop, ∀ m,
      (d.N (c,j)).h m - d.B (c,j) - tau (d.x (c,j)) * (1 - (T c).blockScore m) ∈
        Set.Icc (-lowerError (d.k c) (d.Δ c)) (d.slack c (T c)) := by
  filter_upwards [d.lower T blocks c] with j lo
  intro m
  have hi := (d.upper T bell (c,j)).bound m
  unfold threshold at hi
  exact ⟨by linarith only [lo m], by linarith only [hi]⟩

/-- Taking infima preserves the same two constants, including when
the supremum over finite actions is not attained. -/
theorem regularized_entropy (d : ReadoutFamily) (T : Code → PermutationTest) (bell : d.Bell T)
    (blocks : d.Blocks T) (c : Code) :
    ∀ᶠ j in atTop,
      (d.N (c,j)).hInf - d.B (c,j) - tau (d.x (c,j)) * (1 - (T c).value) ∈
        Set.Icc (-lowerError (d.k c) (d.Δ c)) (d.slack c (T c)) := by
  filter_upwards [d.lower T blocks c] with j lo
  have hx : 0 < d.x (c,j) := d.scale (c,j)
  have ht : 0 < tau (d.x (c,j)) := by unfold tau; positivity
  have lower := regularize_lower (d.N (c,j)) (T c) _ _ _ ht.le lo
  have upper := regularize_upper (d.N (c,j)) (T c) (d.threshold T (c,j)) _ ht
    (d.upper T bell (c,j)).bound
  unfold threshold at upper
  exact ⟨by linarith only [lower], by linarith only [upper]⟩

end ReadoutFamily
end Noncomputability
end

/- Noncomputability.ReadoutReduction -/
section
/-! # From the register identities to the two capacity conclusions -/

namespace Noncomputability
open Asymptotics Filter Nat.Partrec Sampling.Pivot

/-- This reduction uses the estimates proved from the register identities.
It does not assume the four numerical loss bounds in PureAccounting. -/
theorem from_tests_and_readouts (tests : HardTests) (readout : ReadoutConstruction) :
    (∀ e : ℕ → ℝ, Effective e → e =o[atTop] logScale →
      ¬Estimable Channel.Q e AllChannels ∧ ¬Estimable Channel.P e AllChannels ∧
      ¬Estimable Channel.C e AllChannels ∧ ¬Estimable Channel.hInf e AllChannels) ∧
    (∀ δ : ℚ, 0 < δ → ∀ e : ℕ → ℝ, Effective e → e =o[atTop] sqrtLogScale →
      ¬Estimable Channel.Q e (CloseRates δ) ∧ ¬Estimable Channel.P e (CloseRates δ) ∧
      ¬Estimable Channel.C e (CloseRates δ)) := by
  obtain ⟨T,hT,perfect⟩ := tests
  obtain ⟨d,desc,approx,bell,blocks⟩ := readout T hT
  let a := fun i => tau (d.x i)
  have positive (i : Stage) : 0 < a i := by
    have hx : 0 < d.x i := d.scale i
    unfold a tau
    positivity
  have large (c : Code) : Tendsto (fun j => a (c,j)) atTop atTop :=
    tau_tendsto (d.growth c)
  have upper (i : Stage) (m : ℕ) := (d.upper T bell i).bound m
  have lower (c : Code) : ∃ K : ℝ, ∀ᶠ j in atTop, ∀ m,
      d.threshold T (c,j) + a (c,j) * (1 - (T c).blockScore m) - K ≤ (d.N (c,j)).h m := by
    refine ⟨d.slack c (T c) + lowerError (d.k c) (d.Δ c),?_⟩
    filter_upwards [d.lower T blocks c] with j h
    intro m
    unfold ReadoutFamily.threshold a
    linarith only [h m]
  constructor
  · intro e he ho
    have one : HasSharing d.N 1 := by simpa using Sharing.sharing_of_family Sharing.family_compiler d.N desc 1 zero_lt_one
    exact reduction T perfect d.N (d.threshold T) a approx positive large upper lower
      desc one e he.unitApprox ho
  · intro δ hd e he ho
    exact reduction_promised T perfect d.N (d.threshold T) a approx positive large upper lower
      δ (Sharing.sharing_of_family Sharing.family_compiler d.N desc δ hd) e he.unitApprox ho

end Noncomputability
end

/- Noncomputability.RegisterFamily -/
section
/-! # Both capacity conclusions from the two sets of register identities -/

namespace Noncomputability
open Asymptotics Filter Nat.Partrec Sampling Sampling.Pivot PermutationTest
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- The same state gives the estimate (16) and the replacement data. -/
theorem ReadoutFamily.bell_of_registers (d : ReadoutFamily) (T : Code → PermutationTest)
    (h : d.BellRegisters T) : d.Bell T := by
  intro i m σ pair triple
  obtain ⟨ρ,S₀,⟨block⟩,replacement⟩ := h i m σ pair triple
  exact ⟨ρ,S₀,block.upper (dvd_mul_right 2 _) (scale_parameters _ (d.scale i)).1,replacement⟩

/-- Both estimates are derived at every blocklength from the conditional
states, flag laws and graph data in the construction hypothesis. -/
theorem from_tests_and_registers (tests : HardTests) (registers : RegisterConstruction) :
    (∀ e : ℕ → ℝ, Effective e → e =o[atTop] logScale →
      ¬Estimable Channel.Q e AllChannels ∧ ¬Estimable Channel.P e AllChannels ∧
      ¬Estimable Channel.C e AllChannels ∧ ¬Estimable Channel.hInf e AllChannels) ∧
    (∀ δ : ℚ, 0 < δ → ∀ e : ℕ → ℝ, Effective e → e =o[atTop] sqrtLogScale →
      ¬Estimable Channel.Q e (CloseRates δ) ∧ ¬Estimable Channel.P e (CloseRates δ) ∧
      ¬Estimable Channel.C e (CloseRates δ)) := by
  apply from_tests_and_readouts tests
  intro T desc
  obtain ⟨d,code,threshold,bell,blocks⟩ := registers T desc
  exact ⟨d,code,threshold,d.bell_of_registers T bell,blocks⟩

end Noncomputability
end

/- Noncomputability.BlockInput -/
section
/-! # Joint inputs and per-use entropy in the two channel conventions -/

namespace Noncomputability
open Nonadditivity Entropy Channels StateEnsembles FlagEntropy RegularizedHolevo

theorem input_onto {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (ρ : QIT.State B) :
    ∃ τ : DensityMatrix A, (toState τ).reindex e = ρ := by
  let σ := ρ.reindex e.symm
  refine ⟨⟨σ.matrix, σ.pos, σ.trace_eq_one⟩, ?_⟩
  apply QIT.State.ext
  ext i j : 1
  simp [toState, σ]

theorem input_pure {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (e : A ≃ B) (v : A → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
    ∃ (u : B → ℂ) (hu : ∑ i, Complex.normSq (u i) = 1),
      (toState (pureState v hv)).reindex e = toState (pureState u hu) := by
  refine ⟨v ∘ e.symm, (e.symm.sum_comp (fun i => Complex.normSq (v i))).trans hv, ?_⟩
  apply QIT.State.ext
  rfl

theorem block_output_bits (N : Channel) (m : ℕ) (ρ : DensityMatrix (N.BlockInput m)) :
    (toState ((positiveTensorPower N.kraus m).output ρ)).vonNeumann =
      (m+1:ℝ) * N.bits m ρ := by
  rw [Channel.bits, Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ (by positivity)]
  exact (eq_div_iff (Real.log_pos one_lt_two).ne').mpr (toState_entropy _)

end Noncomputability
end

/- Noncomputability.StageOutput -/
section
/-! # The two register bounds from a common tensor-power output -/

namespace Noncomputability
open Asymptotics Nat.Partrec Filter Graph Control Sharing Switching ReferencePurity RealPauli Finset
open Nonadditivity Entropy Channels StateEnsembles FlagEntropy RegularizedHolevo
open Layout Sampling Sampling.Pivot Sampling.Pivot.ReportDraw PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/-- One realization gives a Bell input and the converse on every
normalized vector of the full tensor-power input. -/
theorem StageOutput.registers {L : PermutationTest} {k : ℕ} {G : OfferGraph k k}
    {reps : Fin L.queries → Option (Fin k)} {x D : ℕ} {N : Channel}
    (out : StageOutput L G reps x D N) (plan : Ports.GraphStages L G reps)
    (hx : 1 ≤ x) (pos : 0 < (x:ℝ)⁻¹) (small : (x:ℝ)⁻¹ ≤ 1/(20*(1+17090328)))
    (adm : (k:ℝ) * ((x:ℝ)⁻¹)^5 ≤ rawRate (x:ℝ)⁻¹ / 2)
    (m : ℕ) (σ : Canonical.Vertex L → Perm m)
    (pair : (Canonical.network L).D₂ σ = 0) (triple : (Canonical.network L).D₃ σ = 0) :
    let b := 2*x^40
    let p := (x:ℝ)⁻¹
    let u := stageValue b G p
    let F := identityLoss G p
    (∃ τ S₀, Nonempty (BellBlock m k k b p u F S₀) ∧
      Nonempty (ReplacementBlock m (replacementRate D) (tau x) S₀
        (Repair.pairRejection L (Canonical.representatives L) σ (2^b))
        ((m+1:ℝ) * N.bits m τ))) ∧
    ∀ (v : N.BlockInput m → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1),
      Nonempty (ReadoutBlock L m k k b p u F (replacementRate D)
        ((m+1:ℝ) * N.bits m (pureState v hv))) := by
  intro b p u F
  obtain ⟨C,valid,J,realize⟩ := out
  obtain ⟨r,h,up,act,nn,one,ρ,used,edges,sites,_,hu,ha,_,existsP,⟨E,meas⟩,mean,bell,lower⟩ :=
    plan.2.2.2 b p (dvd_mul_right _ _) pos small adm C valid J m σ pair triple
  obtain ⟨P,e,actual⟩ := realize m r h up act nn one used edges sites hu ha existsP
  have replace (τ : DensityMatrix (N.BlockInput m))
      (ψ : QIT.State (PortWord b r.n × PortWord b r.n))
      (eq : (toState τ).reindex e = ψ) (E) (read : C.Reads ψ E) :
      Nonempty (ReplacementBlock m (replacementRate D) (tau x)
        (comparisonEntropy r (P.channel.applyState ψ) nn one)
        (∑ z, jointLaw C E z * Repair.rejection L reps (agrees r.e z))
        ((m+1:ℝ) * N.bits m τ)) := by
    subst ψ
    rw [← block_output_bits]
    exact actual τ E read
  constructor
  · obtain ⟨τ,eq⟩ := input_onto e ρ
    refine ⟨τ,_,bell P,?_⟩
    rw [← mean E meas]
    exact replace τ ρ eq E meas
  · intro v hv
    obtain ⟨w,hw,eq⟩ := input_pure e v hv
    obtain ⟨⟨E',read⟩,bound⟩ := lower P w hw
    apply bound E' read
    rw [(scale_parameters x hx).2]
    exact replace (pureState v hv) _ eq E' read

theorem StageGraphs.registers {T : Code → PermutationTest} (a : StageGraphs T)
    (N : Stage → Channel) (D : Stage → ℕ)
    (out : ∀ i : Stage, StageOutput (T i.1) (a.G i.1) (a.reps i.1) (a.scale i) (D i) (N i))
    (pos : ∀ i, 1 ≤ a.scale i)
    (lim : ∀ c, Tendsto (fun j => (a.scale (c,j) : ℝ)) atTop atTop) :
    (a.readout N D pos lim).BellRegisters T ∧
      ∀ i : Stage, ∀ m (v : (N i).BlockInput m → ℂ)
        (hv : ∑ j, Complex.normSq (v j) = 1),
        let d := a.readout N D pos lim
        Nonempty (ReadoutBlock (T i.1) m (a.k i.1) (a.k i.1) (d.b i) (d.p i)
          (d.u i) (d.F i) (d.ξ i) ((m+1:ℝ) * (N i).bits m (pureState v hv))) := by
  constructor
  · intro i m σ pair triple
    obtain ⟨hx,hp,small,adm⟩ := a.scale_bounds i
    exact ((out i).registers (a.stages i.1) hx hp small adm m σ pair triple).1
  · intro i m v hv
    obtain ⟨hx,hp,small,adm⟩ := a.scale_bounds i
    obtain ⟨σ,pair,triple,_⟩ := Repair.optimal_pair_rejection (T i.1) m 0
    exact ((out i).registers (a.stages i.1) hx hp small adm m σ pair triple).2 v hv

theorem registers_of_outputs (outputs : OutputConstruction) : RegisterConstruction := by
  intro T desc
  obtain ⟨a,pos,lim,_,threshold⟩ := graphs_and_threshold desc
  obtain ⟨N,D,code,dim,out⟩ := outputs T desc a
  obtain ⟨bell,blocks⟩ := a.registers N D out pos lim
  refine ⟨a.readout N D pos lim,code,(threshold N D dim).unitApprox,bell,?_⟩
  intro c
  exact Filter.Eventually.of_forall fun j => blocks (c,j)

theorem from_tests_and_outputs (tests : HardTests) (outputs : OutputConstruction) :
    (∀ e : ℕ → ℝ, Effective e → e =o[atTop] logScale →
      ¬Estimable Channel.Q e AllChannels ∧ ¬Estimable Channel.P e AllChannels ∧
      ¬Estimable Channel.C e AllChannels ∧ ¬Estimable Channel.hInf e AllChannels) ∧
    (∀ δ : ℚ, 0 < δ → ∀ e : ℕ → ℝ, Effective e → e =o[atTop] sqrtLogScale →
      ¬Estimable Channel.Q e (CloseRates δ) ∧ ¬Estimable Channel.P e (CloseRates δ) ∧
      ¬Estimable Channel.C e (CloseRates δ)) := by
  exact from_tests_and_registers tests (registers_of_outputs outputs)

end Noncomputability
end

/- Noncomputability.ComparisonReduction -/
section
/-! # Noncomputability from a single family of comparison channels -/

namespace Noncomputability
open Asymptotics Nat.Partrec Filter Graph Control Sharing Switching ReferencePurity RealPauli Finset
open Nonadditivity Entropy Channels StateEnsembles FlagEntropy RegularizedHolevo
open Layout Sampling Sampling.Pivot Sampling.Pivot.ReportDraw PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem ComparisonFamily.outputs {T : Code → PermutationTest} {a : StageGraphs T}
    (c : ComparisonFamily a) :
    ∃ N : Stage → Channel, Described N ∧ ∀ i : Stage,
      StageOutput (T i.1) (a.G i.1) (a.reps i.1) (a.scale i) (c.d i) (N i) := by
  let instFinite := c.fd
  let instDecide := c.dd
  let instInhabited : ∀ i, Nonempty (c.D i) := fun i => ⟨c.z i⟩
  let W := fun i => replacementWidth (a.scale i) (Fintype.card (c.D i))
  have dim (i : Stage) : Fintype.card (c.D i) = c.d i :=
    (Fintype.card_congr (c.f i).symm).trans (Fintype.card_fin _)
  choose M query using fun i : Stage =>
    query_rule_exists (c.C i) (T i.1) (a.reps i.1)
  choose R F N spec using fun i : Stage =>
    replacement_site (a.scale i) (a.scale_bounds i).1 (T i.1) (c.z i) (c.Q i) (M i)
  obtain ⟨Z,desc,number⟩ := compile_site c.n c.d a.scale W c.e c.f c.z c.zero
    (fun i => T i.1) c.Q M R F N (fun i => by unfold W; rw [dim])
    (fun i => (spec i).1) (fun i => (spec i).2.1)
    (fun i => by rw [← dim i]; exact (spec i).2.2)
    c.E c.P c.nc c.dc a.scale_comp c.ec c.pc c.entries
    (fun i j l => (pass_entry _ _ _ _ (query i) j l).trans (c.pass i j l))
  refine ⟨Z,desc,?_⟩
  intro i
  obtain ⟨e,f,unit⟩ := number i
  rw [← dim i]
  exact (c.compare i).output (T i.1) (a.reps i.1) (a.scale_bounds i).1 (c.z i)
    (c.C i) (c.Q i) (M i) (R i) (F i) (N i) (query i)
    (spec i).1 (spec i).2.1 (spec i).2.2 (Z i) e f unit

theorem outputs_of_comparisons (build : ComparisonConstruction) : OutputConstruction := by
  intro T desc a
  obtain ⟨c⟩ := build T desc a
  obtain ⟨N,code,out⟩ := c.outputs
  exact ⟨N,c.d,code,c.dc,out⟩

/-- A single sequence of tests and a comparison family on one choice of
graphs suffice. No construction for unrelated tests is required. -/
theorem ComparisonFamily.noncomputability {T : Code → PermutationTest} {a : StageGraphs T}
    (c : ComparisonFamily a) (perfect : ∀ t, (t.eval 0).Dom ↔ (T t).value = 1) :
    (∀ e : ℕ → ℝ, Effective e → e =o[atTop] logScale →
      ¬Estimable Channel.Q e AllChannels ∧ ¬Estimable Channel.P e AllChannels ∧
      ¬Estimable Channel.C e AllChannels ∧ ¬Estimable Channel.hInf e AllChannels) ∧
    (∀ δ : ℚ, 0 < δ → ∀ e : ℕ → ℝ, Effective e → e =o[atTop] sqrtLogScale →
      ¬Estimable Channel.Q e (CloseRates δ) ∧ ¬Estimable Channel.P e (CloseRates δ) ∧
      ¬Estimable Channel.C e (CloseRates δ)) := by
  obtain ⟨N,desc,out⟩ := c.outputs
  have pos (i : Stage) := (a.scale_bounds i).1
  let d := a.readout N c.d pos a.growth
  obtain ⟨registers,blocks⟩ := a.registers N c.d out pos a.growth
  have bell : d.Bell T := d.bell_of_registers T registers
  have joint : d.Blocks T :=
    fun t => Filter.Eventually.of_forall fun j => blocks (t,j)
  have approx : UnitApprox (d.threshold T) := (a.effective N c.dc pos a.growth).unitApprox
  let gain := fun i => tau (d.x i)
  have positive (i : Stage) : 0 < gain i := by
    have hx : 0 < d.x i := d.scale i
    unfold gain tau
    positivity
  have large (t : Code) : Tendsto (fun j => gain (t,j)) atTop atTop :=
    tau_tendsto (d.growth t)
  have upper (i : Stage) (m : ℕ) := (d.upper T bell i).bound m
  have lower (t : Code) : ∃ K : ℝ, ∀ᶠ j in atTop, ∀ m,
      d.threshold T (t,j) + gain (t,j) * (1 - (T t).blockScore m) - K ≤ (d.N (t,j)).h m := by
    refine ⟨d.slack t (T t) + lowerError (d.k t) (d.Δ t),?_⟩
    filter_upwards [d.lower T joint t] with j h
    intro m
    unfold ReadoutFamily.threshold gain
    linarith only [h m]
  constructor
  · intro e he ho
    have share : HasSharing d.N 1 := by
      simpa using Sharing.sharing_of_family Sharing.family_compiler d.N desc 1 zero_lt_one
    exact reduction T perfect d.N (d.threshold T) gain approx positive large upper lower
      desc share e he.unitApprox ho
  · intro δ hd e he ho
    exact reduction_promised T perfect d.N (d.threshold T) gain approx positive large upper lower
      δ (Sharing.sharing_of_family Sharing.family_compiler d.N desc δ hd) e he.unitApprox ho

theorem from_tests_and_comparisons (tests : HardTests) (build : ComparisonConstruction) :
    (∀ e : ℕ → ℝ, Effective e → e =o[atTop] logScale →
      ¬Estimable Channel.Q e AllChannels ∧ ¬Estimable Channel.P e AllChannels ∧
      ¬Estimable Channel.C e AllChannels ∧ ¬Estimable Channel.hInf e AllChannels) ∧
    (∀ δ : ℚ, 0 < δ → ∀ e : ℕ → ℝ, Effective e → e =o[atTop] sqrtLogScale →
      ¬Estimable Channel.Q e (CloseRates δ) ∧ ¬Estimable Channel.P e (CloseRates δ) ∧
      ¬Estimable Channel.C e (CloseRates δ)) := by
  exact from_tests_and_outputs tests (outputs_of_comparisons build)

end Noncomputability
end

/- Noncomputability.RuleCopiesModel -/
section
/-! # Independent copies of the public comparison rule -/

noncomputable section
namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000

variable {m k n b : ℕ}

/-- All proposals are local to a use. The numbering may interleave
different uses, and no relation between their input states is imposed. -/
structure RuleCopies (d : PortRule m k n) (L : Fin (m+1) → PortRule 0 k k) : Prop where
  index : ∀ v i, (L v).e (0,i) = i
  sites : ∀ v, (L v).V = d.V
  edges : ∀ v w i j, (d.e (v,i), d.e (w,j)) ∈ d.G ↔ v = w ∧ (i,j) ∈ (L v).G
  left : ∀ v i, d.w.1 (d.e (v,i)) = Sum.map id (fun j => d.e (v,j)) ((L v).w.1 i)
  right : ∀ v i, d.w.2 (d.e (v,i)) = Sum.map id (fun j => d.e (v,j)) ((L v).w.2 i)
  coins : ∀ v i, d.c (v,i) = (L v).c (0,i)

def siteReports (e : Repair.Port m (Fin k) ≃ Fin n) (z : PortReports b n)
    (v : Fin (m+1)) : PortReports b k :=
  (fun i => z.1 (e (v,i)), fun i => z.2 (e (v,i)))

/-- Entries of the global difference array between different uses
are fixed at zero. -/
def joinFinal (e : Repair.Port m (Fin k) ≃ Fin n)
    (p : Fin (m+1) → FinalRecord b k) : FinalRecord b n :=
  (fun u => if (e.symm u.1).1 = (e.symm u.2).1 then
      (p (e.symm u.1).1).1 ((e.symm u.1).2,(e.symm u.2).2) else 0,
   fun i => (p (e.symm i).1).2.1 (e.symm i).2,
   fun i => (p (e.symm i).1).2.2 (e.symm i).2)

def siteSlots (m k : ℕ) : (Fin (m+1) × Slot 0 k) ≃ Slot m k where
  toFun u := ((u.1,u.2.1.2),u.2.2)
  invFun u := (u.1.1,(0,u.1.2),u.2)
  left_inv := by rintro ⟨v,⟨j,i⟩,t⟩; rw [show j = 0 from Fin.eq_zero j]
  right_inv _ := rfl

end Noncomputability.Sampling.Pivot
end
end

/- Noncomputability.RuleCopies -/
section
/-! # Public comparisons use only pairs of ports in the same copy -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000

variable {m k n b : ℕ}

variable {d : PortRule m k n} {L : Fin (m+1) → PortRule 0 k k}

theorem joinFinal_injective (e : Repair.Port m (Fin k) ≃ Fin n) :
    Function.Injective (joinFinal (b := b) e) := by
  intro p q h
  funext v
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext ⟨i,j⟩
    simpa [joinFinal] using congrArg (fun z => z.1 (e (v,i),e (v,j))) h
  · funext i
    simpa [joinFinal] using congrArg (fun z => z.2.1 (e (v,i))) h
  · funext i
    simpa [joinFinal] using congrArg (fun z => z.2.2 (e (v,i))) h

private theorem nominate_at (e : Repair.Port m (Fin k) ≃ Fin n)
    (v : Fin (m+1)) (x : Nomination.Port k) (j : Fin k) :
    Sum.map id (fun t => e (v,t)) x = Sum.inr (e (v,j)) ↔ x = .inr j := by
  cases x <;> simp

private theorem chosen_at (e : Repair.Port m (Fin k) ≃ Fin n)
    (V : Masks k) (v : Fin (m+1)) (i : Fin k) :
    e (v,i) ∈ representatives e V ↔ i ∈ V := by
  simp [representatives]

theorem RuleCopies.checked (h : RuleCopies d L) (v : Fin (m+1)) (i : Fin k) :
    d.e (v,i) ∈ d.checked ↔ i ∈ (L v).checked := by
  have loc := chosen_at (L v).e (L v).V 0 i
  rw [h.index, h.sites] at loc
  simp only [PortRule.checked, checks, mem_filter, chosen_at, loc, h.left, h.right,
    nominate_at, h.sites]

theorem RuleCopies.executed (h : RuleCopies d L) (v w : Fin (m+1)) (i j : Fin k) :
    (d.e (v,i),d.e (w,j)) ∈ d.edges ↔ v = w ∧ (i,j) ∈ (L v).edges := by
  simp only [PortRule.edges, mem_filter, h.edges]
  by_cases eq : v = w
  · subst w
    simp only [h.left, h.right, nominate_at, true_and]
  · simp [eq]

theorem RuleCopies.widths (h : RuleCopies d L) (v : Fin (m+1)) (i : Fin k) :
    d.first (d.e (v,i)) = (L v).first i ∧
      d.second (d.e (v,i)) = (L v).second i := by
  have fst : d.e (v,i) ∈ d.edges.image Prod.fst ↔ i ∈ (L v).edges.image Prod.fst := by
    constructor
    · rintro H
      obtain ⟨⟨a,b⟩,mem,rfl'⟩ := mem_image.mp H
      change a = d.e (v,i) at rfl'
      subst a
      obtain ⟨⟨w,j⟩,rfl⟩ := d.e.surjective b
      exact mem_image.mpr ⟨(i,j),((h.executed v w i j).mp mem).2,rfl⟩
    · intro H
      obtain ⟨⟨a,j⟩,mem,rfl'⟩ := mem_image.mp H
      change a = i at rfl'
      subst a
      exact mem_image.mpr ⟨_,(h.executed v v i j).mpr ⟨rfl,mem⟩,rfl⟩
  have snd : d.e (v,i) ∈ d.edges.image Prod.snd ↔ i ∈ (L v).edges.image Prod.snd := by
    constructor
    · intro H
      obtain ⟨⟨a,b⟩,mem,rfl'⟩ := mem_image.mp H
      change b = d.e (v,i) at rfl'
      subst b
      obtain ⟨⟨w,j⟩,rfl⟩ := d.e.surjective a
      obtain ⟨rfl,he⟩ := (h.executed w v j i).mp mem
      exact mem_image.mpr ⟨(j,i),he,rfl⟩
    · intro H
      obtain ⟨⟨j,a⟩,mem,rfl'⟩ := mem_image.mp H
      change a = i at rfl'
      subst a
      exact mem_image.mpr ⟨_,(h.executed v v j i).mpr ⟨rfl,mem⟩,rfl⟩
  have width_eq (x : Nomination.Port k) :
      width (Sum.map id (fun t => d.e (v,t)) x) = width x := by cases x <;> rfl
  simp only [PortRule.first, PortRule.second, post, fst, snd, h.checked, Function.comp_apply,
    h.left, h.right, width_eq, and_self]

theorem RuleCopies.finish (h : RuleCopies d L) (z : PortReports b n) :
    d.finish z = joinFinal d.e (fun v => (L v).finish (siteReports d.e z v)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext ⟨i,j⟩
    obtain ⟨⟨v,a⟩,rfl⟩ := d.e.surjective i
    obtain ⟨⟨w,c⟩,rfl⟩ := d.e.surjective j
    by_cases hv : v = w
    · subst w
      simp [PortRule.finish, joinFinal, diffs, h.executed, PortRule.full, siteReports]
    · simp [PortRule.finish, joinFinal, diffs, h.executed, hv]
  · funext i
    obtain ⟨⟨v,a⟩,rfl⟩ := d.e.surjective i
    simp [PortRule.finish, joinFinal, PortRule.keep, (h.widths v a).1, siteReports]
  · funext i
    obtain ⟨⟨v,a⟩,rfl⟩ := d.e.surjective i
    simp [PortRule.finish, joinFinal, PortRule.keep, (h.widths v a).2, siteReports]

theorem RuleCopies.active (h : RuleCopies d L) (z : PortReports b n)
    (v : Fin (m+1)) (u : Slot 0 k) :
    siteSlots m k (v,u) ∈ d.active (PortRule.full z) ↔
      u ∈ (L v).active (PortRule.full (siteReports d.e z v)) := by
  obtain ⟨⟨w,i⟩,t⟩ := u
  rw [show w = 0 from Fin.eq_zero w]
  simp [siteSlots, PortRule.active, h.coins, h.index, h.checked, h.sites, agrees,
    PortRule.full, siteReports]
  by_cases eq : (z.1 (d.e (v,i))).1 = (z.2 (d.e (v,i))).1 <;> simp [eq]

theorem RuleCopies.fresh (h : RuleCopies d L) (z : PortReports b n) (x y : Strings m k b) :
    (freshWords (d.active (PortRule.full z)) b).matrix x y =
      ∏ v, (freshWords ((L v).active (PortRule.full (siteReports d.e z v))) b).matrix
        (fun u => x (siteSlots m k (v,u))) (fun u => y (siteSlots m k (v,u))) := by
  simp_rw [fresh_word_entries]
  rw [← Equiv.prod_comp (siteSlots m k), Fintype.prod_prod_type]
  refine prod_congr rfl fun v _ => prod_congr rfl fun u _ => ?_
  simp only [h.active z v u]

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.BranchGroupModel -/
section
/-! # Grouping both report arrays and the residual registers by channel use -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096

def groupBranch {m k n b : ℕ} (e : Repair.Port m (Fin k) ≃ Fin n) :
    (PortReports b n × (Fin n → Pair b)) ≃
      (Fin (m+1) → PortReports b k × (Fin k → Pair b)) :=
  pairRows (pairRows (groupPorts e (PortData b)) (groupPorts e (PortData b)))
    (groupPorts e (Pair b))

def localBranchInput (b k : ℕ) : SiteInput b k ≃ (PortWord b k × PortWord b k) :=
  (atoms b k).symm

end Noncomputability.Sampling.Pivot.ReportDraw
end
end

/- Noncomputability.FinePortModel -/
section
/-! # Complete random choices of a single use -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

variable {m k b n Δ : ℕ} {p F : ℝ}

/-- Keep the full draw at each port, including choices invisible in its report. -/
abbrev FinePort (b n : ℕ) :=
  PortTrial b × (Decision n × Decision n) × Hash b × (Fin 3 × Mask.Flag (Graph.widths b)) × Bool

abbrev FineSite (b k : ℕ) := Fin k → FinePort b k

def singleSiteIndex (k : ℕ) : Repair.Port 0 (Fin k) ≃ Fin k :=
  ⟨Prod.snd, (fun i => (0, i)), (fun ⟨v,_⟩ => by rw [Fin.eq_zero v]), fun _ => rfl⟩

def trialAt (ω : BellDraw b n) (i : Fin n) : PortTrial b :=
  ((Mask.portSet ω.1.1 i, decide (i ∈ ω.1.2.1), ω.1.2.2.1 i, ω.1.2.2.2 i),
    decide (i ∈ ω.2.1), decide (i ∈ ω.2.2))

def assembleDraw (x : Fin n → PortTrial b) : BellDraw b n :=
  ((univ.filter (fun p => p.2 ∈ (x p.1).1.1), univ.filter (fun i => (x i).1.2.1),
    (fun i => (x i).1.2.2.1), fun i => (x i).1.2.2.2),
    univ.filter (fun i => (x i).2.1), univ.filter (fun i => (x i).2.2))

/-- Flatten the full flags. The two survival bits are put back into the decisions. -/
def fineView (e : Repair.Port m (Fin k) ≃ Fin n)
    (z : Keeps n × Initial m k b n) (i : Fin n) : FinePort b n :=
  let x := splitFull.symm (z.1,z.2.1)
  (trialAt x.1.1 i, (x.1.2.1.1 i,x.1.2.1.2 i), x.1.2.2 i, z.2.2 i, x.2 (e.symm i))

def assembleFine (e : Repair.Port m (Fin k) ≃ Fin n) (x : Fin n → FinePort b n) :
    Keeps n × Initial m k b n :=
  let full : FullDraw m k b n :=
    ((assembleDraw (fun i => (x i).1),
      ((fun i => (x i).2.1.1),fun i => (x i).2.1.2),fun i => (x i).2.2.1),
      fun j => (x (e j)).2.2.2.2)
  let v := splitFull full
  (v.1, v.2, fun i => (x i).2.2.2.1)

def liftDecision (f : Fin k → Fin n) (d : Decision k) : Decision n :=
  (d.1,d.2.1,d.2.2.map f)

def liftFinePort (f : Fin k → Fin n) (x : FinePort b k) : FinePort b n :=
  (x.1, (liftDecision f x.2.1.1,liftDecision f x.2.1.2), x.2.2)

/-- Each nomination names a type at the same site. Translate it to the global numbering. -/
def fineSitePort (e : Repair.Port m (Fin k) ≃ Fin n)
    (x : Fin (m+1) → FineSite b k) : Keeps n × Initial m k b n :=
  assembleFine e fun i => liftFinePort (embedAt e i) (x (e.symm i).1 (e.symm i).2)

def singleSitePort (x : FineSite b k) : Keeps k × Initial 0 k b k :=
  fineSitePort (singleSiteIndex k) (fun _ => x)

def finePortMass (p t : ℝ) (P R : Fin n → ℝ) (coin : Bool → ℝ) (z : FinePort b n) : ℝ :=
  portTrialMass p z.1 *
    (decisionMass (rawRate p) t (p^3) P z.2.1.1 * decisionMass p t (p^3) R z.2.1.2) *
    (Fintype.card (Hash b) : ℝ)⁻¹ * coin z.2.2.2.2 *
    ((1/3:ℝ) * Mask.weight (Graph.widths b) z.2.2.2.1.2)

def fineSiteMass (g : OfferGraph k Δ) (p : ℝ) (x : FineSite b k) : ℝ :=
  ∏ i, finePortMass p (typeShare i) (g.rate (p^5) i) (fun j => g.rate (p^5) j i)
    (checkBit g.S (checkBias p) i) (x i)

end Noncomputability.Sampling.Pivot.ReportDraw
end
end


