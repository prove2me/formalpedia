-- Prove2me | Definitions.hex_e9.hex_31.Def_NCEntropy01
-- name    : NCEntropy01
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:19:21.204692+00:00
-- url     : https://prove2.me/theorems/e9313dea-849e-580c-a909-3dd306b59c85
-- title:
--   Product channels and the replacement experiment
-- statement:
--   A product of local channels is specified on matrix units, which fixes its action on arbitrary joint inputs. At a replaced site the test acts on the query bits and emits a zero word on acceptance or a fresh uniform word on rejection. The public flags, measured control records and conditional entropies describe what remains available to the receiver.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.SiteProductModel, Noncomputability.ObservationLawModel, Noncomputability.NumberChannel, Noncomputability.NumberFamily.

import Definitions.hex_3f.hex_ca.Def_NCCode06
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Star.BigOperators

/- Noncomputability.SiteProductModel -/
section
/-! # Product channels and the one-site replacement rule -/

noncomputable section
namespace Noncomputability.Sampling
open Sharing Finset
open scoped Classical

variable {I A B D : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]

/-- Equality on all matrix units determines the channel on entangled inputs. -/
def Across (P : I → QIT.Channel A B) (Q : QIT.Channel (I → A) (I → B)) : Prop :=
  ∀ (i j : I → A) (u v : I → B),
    Q.map (Matrix.single i j 1) u v =
      ∏ t, (P t).map (Matrix.single (i t) (j t) 1) (u t) (v t)

/-- The fresh word is uniform on rejection and zero on acceptance. -/
def replacementWord (W : ℕ) (reject : Bool) : QIT.State (Word W) :=
  if reject then QIT.State.maximallyMixed (Word W)
  else QIT.Classical.basisState (0 : Word W)

def wordEntry (W : ℕ) (a : ℝ) (u v : Word W) : ℂ :=
  (a : ℂ) * (replacementWord W false).matrix u v +
    (1 - (a : ℂ)) * (replacementWord W true).matrix u v

/-- Measure the query bits, use the test table and discard the decision. -/
def WordRule (T : PermutationTest) (W : ℕ)
    (M : QIT.Channel A (Fin T.queries → Bool)) (R : QIT.Channel A (Word W)) : Prop :=
  ∀ (i j : A) (u v : Word W),
    R.map (Matrix.single i j 1) u v =
      ∑ y, M.map (Matrix.single i j 1) y y * wordEntry W (T.table y) u v

/-- Pad the unused output by one fixed basis vector in each branch. -/
def Padded {W : ℕ} (d : D) (Q : QIT.Channel A D) (R : QIT.Channel A (Word W))
    (F : Bool → QIT.Channel A (D × Word W)) : Prop :=
  (∀ (i j : A) u v, (F false).map (Matrix.single i j 1) u v =
    if u.2 = 0 ∧ v.2 = 0 then Q.map (Matrix.single i j 1) u.1 v.1 else 0) ∧
  (∀ (i j : A) u v, (F true).map (Matrix.single i j 1) u v =
    if u.1 = d ∧ v.1 = d then R.map (Matrix.single i j 1) u.2 v.2 else 0)

/-- A single visible choice between the comparison and replacement branches. -/
def WithFlags {J : Type} [Fintype J] [DecidableEq J]
    (q : J → ℝ) (F : J → QIT.Channel A B) (N : QIT.Channel A (J × B)) : Prop :=
  ∀ (i j : A) (s t : J) (u v : B), N.map (Matrix.single i j 1) (s,u) (t,v) =
    if s = t then (q s : ℂ) * (F s).map (Matrix.single i j 1) u v else 0

def toss (ξ : ℝ) (s : Bool) := if s then ξ else 1-ξ


end Noncomputability.Sampling
end
end

/- Noncomputability.ObservationLawModel -/
section
/-! # Joint observations after processing a side system -/

noncomputable section
namespace Noncomputability.Sampling

/-- The diagonal law after a channel on the second register. The input
may be entangled and need not be diagonal on either register. -/
def observationLaw {A B Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Z] [DecidableEq Z] (Γ : QIT.Channel B Z) (ρ : QIT.State (A × B)) : A × Z → ℝ :=
  fun i => ((((QIT.Channel.idChannel A).prod Γ).applyState ρ).matrix i i).re

end Noncomputability.Sampling
end
end

/- Noncomputability.NumberChannel -/
section
/-! # Numbering a channel in prescribed input and output coordinates -/

namespace Noncomputability.Sampling
open Nonadditivity Channels QIT.MatrixMap

theorem number_channel {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B] {a b : ℕ} (e : Fin a ≃ A) (f : Fin b ≃ B) (L : QIT.Channel A B) :
    ∃ (N : Noncomputability.Channel) (g : Fin N.input ≃ A) (h : Fin N.output ≃ B),
      (∀ i j u v, N.kraus.map (Matrix.single i j 1) u v =
        L.map (Matrix.single (g i) (g j) 1) (h u) (h v)) ∧
      (∀ i, (e.symm (g i)).val = i.val) ∧
      (∀ u, (f.symm (h u)).val = u.val) ∧ N.input = a ∧ N.output = b := by
  obtain ⟨K,hK⟩ := exists_kraus_of_choi_psd L.map L.completelyPositive
  let P : KrausChannel A B (A × B) :=
    { kraus := K
      complete := by
        have tp := L.tracePreserving
        rw [hK] at tp
        simpa only [krausAdjoint, Matrix.mul_one] using krausAdjoint_one_of_tracePreserving K tp }
  let N : Noncomputability.Channel :=
    { input := a
      output := b
      env := Fintype.card (A × B)
      input_pos := by rw [← Fintype.card_fin a, Fintype.card_congr e]; exact Fintype.card_pos
      output_pos := by rw [← Fintype.card_fin b, Fintype.card_congr f]; exact Fintype.card_pos
      kraus := (P.reindex e.symm f.symm).reindexKraus (Fintype.equivFin _) }
  refine ⟨N,e,f,?_,fun i => congrArg Fin.val (e.symm_apply_apply i),
    fun u => congrArg Fin.val (f.symm_apply_apply u),rfl,rfl⟩
  intro i j u v
  have unit : Matrix.single i j (1 : ℂ) =
      Matrix.reindex e.symm e.symm (Matrix.single (e i) (e j) 1) := by
    ext x y : 1
    simp [Matrix.single_apply, e.injective.eq_iff]
  dsimp only [N]
  rw [KrausChannel.reindexKraus_map, unit, KrausChannel.reindex_map, hK]
  rfl

end Noncomputability.Sampling
end

/- Noncomputability.NumberFamily -/
section
/-! # Uniform channel descriptions in prescribed coordinates -/

namespace Noncomputability.Sampling

theorem number_family {α : Type} [Primcodable α] {A B : α → Type}
    [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
    [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]
    [∀ t, Nonempty (A t)] [∀ t, Nonempty (B t)]
    (L : ∀ t, QIT.Channel (A t) (B t)) (a b : α → ℕ)
    (e : ∀ t, Fin (a t) ≃ A t) (f : ∀ t, Fin (b t) ≃ B t)
    (E : α × ℕ × ℕ × ℕ × ℕ → Fraction) (ha : Computable a) (hb : Computable b)
    (he : Computable E)
    (ok : ∀ t i j u v, (L t).map (Matrix.single i j 1) u v =
      ((E (t, ((e t).symm i).val, ((f t).symm u).val, ((e t).symm j).val,
        ((f t).symm v).val)).rat : ℂ)) :
    ∃ N : α → Noncomputability.Channel, Described N ∧
      ∀ t, ∃ (g : Fin (N t).input ≃ A t) (h : Fin (N t).output ≃ B t),
        ∀ i j u v, (N t).kraus.map (Matrix.single i j 1) u v =
          (L t).map (Matrix.single (g i) (g j) 1) (h u) (h v) := by
  choose N g h spec using fun t => number_channel (e t) (f t) (L t)
  refine ⟨N, ?_, fun t => ⟨g t,h t,(spec t).1⟩⟩
  have hi : Computable fun t => (N t).input :=
    ha.of_eq fun t => (spec t).2.2.2.1.symm
  have ho : Computable fun t => (N t).output :=
    hb.of_eq fun t => (spec t).2.2.2.2.symm
  refine Sharing.described_of_entries N E hi ho he ?_
  intro t i u j v
  obtain ⟨entry,input,output,_,_⟩ := spec t
  change (N t).kraus.map (Matrix.single i j 1) u v = _
  rw [entry, ok, input, output, input, output]

end Noncomputability.Sampling
end

/- Noncomputability.CompileSite -/
section
/-! # Effective descriptions of channels with a visible replacement flag -/

namespace Noncomputability.Sampling
open Sharing
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

noncomputable section

private theorem word_response {A : Type} [Fintype A] [DecidableEq A]
    {T : PermutationTest} {W : ℕ} {M : QIT.Channel A (Fin T.queries → Bool)}
    {R : QIT.Channel A (Word W)} (rule : WordRule T W M R)
    (i j : A) (p : ℂ)
    (pass : (∑ y, M.map (Matrix.single i j 1) y y * (T.table y : ℂ)) = p)
    (u v : Word W) :
    R.map (Matrix.single i j 1) u v =
      (if u = 0 ∧ v = 0 then p else 0) +
      (if u = v then ((if i = j then 1 else 0) - p) * ((2:ℂ)^W)⁻¹ else 0) := by
  have total : (∑ y, M.map (Matrix.single i j 1) y y) = if i = j then 1 else 0 :=
    (M.tracePreserving _).trans (QIT.trace_single_one i j)
  have fail : (∑ y, M.map (Matrix.single i j 1) y y * (1 - (T.table y : ℂ))) =
      (if i = j then 1 else 0) - p := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, total, pass]
  have card : Fintype.card (Word W) = 2^W := by simp [Word, ZMod.card]
  rw [rule]
  simp only [wordEntry, Complex.ofReal_ratCast, mul_add, ← mul_assoc,
    Finset.sum_add_distrib, ← Finset.sum_mul, pass, fail]
  simp [replacementWord, Matrix.single_apply, Matrix.one_apply, card, eq_comm]

private theorem named_if {β : Type} [Primcodable β] {i j : β → ℕ} {p q : β → ℝ}
    (hi : Computable i) (hj : Computable j) (hp : Named p) (hq : Named q) :
    Named (fun z => if i z = j z then p z else q z) := by
  simpa only [decide_eq_true_eq] using Named.cond (Primrec.eq.decide.to_comp.comp hi hj) hp hq

/-- The two output digits after the flag are the original output and the
replacement word. Each local branch sets its unused digit to zero. -/
private def siteEntry (ξ : ℝ) (k i j s t u v b c : ℕ) (q p : ℝ) : ℝ :=
  let fresh := (if b = 0 ∧ c = 0 then p else 0) +
    (if b = c then ((if i = j then 1 else 0) - p) * (k : ℝ)⁻¹ else 0)
  if s = t then
    if s = 0 then (1-ξ) * (if b = 0 ∧ c = 0 then q else 0)
    else ξ * (if u = 0 ∧ v = 0 then fresh else 0)
  else 0

private theorem named_siteEntry {β : Type} [Primcodable β]
    {ξ : β → ℝ} {k i j s t u v b c : β → ℕ} {q p : β → ℝ}
    (hξ : Named ξ) (hk : Computable k) (hi : Computable i) (hj : Computable j)
    (hs : Computable s) (ht : Computable t) (hu : Computable u) (hv : Computable v)
    (hb : Computable b) (hc : Computable c) (hq : Named q) (hp : Named p) :
    Named (fun x => siteEntry (ξ x) (k x) (i x) (j x) (s x) (t x)
      (u x) (v x) (b x) (c x) (q x) (p x)) := by
  have zero : Named (fun _ : β => (0:ℝ)) := by simpa using Named.const (α := β) 0
  have one : Named (fun _ : β => (1:ℝ)) := by simpa using Named.const (α := β) 1
  have h0 : Computable (fun _ : β => (0:ℕ)) := Computable.const _
  have noWord {r : β → ℝ} (hr : Named r) :=
    named_if hb h0 (named_if hc h0 hr zero) zero
  have fail := (named_if hi hj one zero).sub hp
  have fresh := (noWord hp).add (named_if hb hc (fail.mul (Named.nat hk).inv) zero)
  simp only [siteEntry, ite_and]
  exact named_if hs ht (named_if hs h0 ((one.sub hξ).mul (noWord hq))
    (hξ.mul (named_if hu h0 (named_if hv h0 fresh zero) zero))) zero

private abbrev Index (α : Type) := α × ℕ × ℕ × ℕ × ℕ

private def siteTable {α : Type} (d k : α → ℕ) (E : Index α → Fraction)
    (P : α × ℕ × ℕ → Fraction) (z : Index α) : ℝ :=
  let t := z.1
  let i := z.2.1
  let u := z.2.2.1
  let j := z.2.2.2.1
  let v := z.2.2.2.2
  let m := d t * k t
  let U := u % m / k t
  let V := v % m / k t
  siteEntry (replacementRate (d t)) (k t) i j (u/m) (v/m) U V
    (u % m % k t) (v % m % k t) (E (t,i,U,j,V)).val (P (t,i,j)).val

open Computable in
private theorem named_siteTable {α : Type} [Primcodable α] {d k : α → ℕ}
    {E : Index α → Fraction} {P : α × ℕ × ℕ → Fraction}
    (hd : Computable d) (hk : Computable k) (he : Computable E) (hp : Computable P) :
    Named (siteTable d k E P) := by
  have x : Computable (fun z : Index α => z.1) := fst
  have i : Computable (fun z : Index α => z.2.1) := fst.comp snd
  have u : Computable (fun z : Index α => z.2.2.1) := fst.comp (snd.comp snd)
  have j : Computable (fun z : Index α => z.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have v : Computable (fun z : Index α => z.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have K := hk.comp x
  have m := Primrec.nat_mul.to_comp.comp (hd.comp x) K
  have U := Primrec.nat_mod.to_comp.comp u m
  have V := Primrec.nat_mod.to_comp.comp v m
  have first := Primrec.nat_div.to_comp.comp U K
  have second := Primrec.nat_div.to_comp.comp V K
  exact named_siteEntry (Named.replacementRate (hd.comp x)) K i j
    (Primrec.nat_div.to_comp.comp u m) (Primrec.nat_div.to_comp.comp v m) first second
    (Primrec.nat_mod.to_comp.comp U K) (Primrec.nat_mod.to_comp.comp V K)
    ⟨_,he.comp (x.pair (i.pair (first.pair (j.pair second)))),fun _ => rfl⟩
    ⟨_,hp.comp (x.pair (i.pair j)),fun _ => rfl⟩

private theorem left_digit {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val / n = i.val :=
  congrArg (fun z => z.1.val) (finProdFinEquiv.symm_apply_apply (i,j))

private theorem right_digit {m n : ℕ} (i : Fin m) (j : Fin n) :
    (finProdFinEquiv (i,j)).val % n = j.val :=
  congrArg (fun z => z.2.val) (finProdFinEquiv.symm_apply_apply (i,j))

/-- The replacement branch requires only the aggregate acceptance effect
on matrix units. A numbering of the individual queries is unnecessary. -/
theorem compile_site {α : Type} [Primcodable α] {A D : α → Type}
    [∀ t, Fintype (A t)] [∀ t, DecidableEq (A t)]
    [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)]
    [∀ t, Nonempty (A t)] [∀ t, Nonempty (D t)]
    (a d x W : α → ℕ) (e : ∀ t, Fin (a t) ≃ A t) (f : ∀ t, Fin (d t) ≃ D t)
    (z : ∀ t, D t) (hz : ∀ t, ((f t).symm (z t)).val = 0)
    (T : α → PermutationTest)
    (Q : ∀ t, QIT.Channel (A t) (D t))
    (M : ∀ t, QIT.Channel (A t) (Fin (T t).queries → Bool))
    (R : ∀ t, QIT.Channel (A t) (Word (W t)))
    (F : ∀ t, Bool → QIT.Channel (A t) (D t × Word (W t)))
    (N : ∀ t, QIT.Channel (A t) (Bool × D t × Word (W t)))
    (width : ∀ t, W t = replacementWidth (x t) (d t))
    (rule : ∀ t, WordRule (T t) (W t) (M t) (R t))
    (pad : ∀ t, Padded (z t) (Q t) (R t) (F t))
    (flags : ∀ t, WithFlags (toss (replacementRate (d t))) (F t) (N t))
    (E : α × ℕ × ℕ × ℕ × ℕ → Fraction) (P : α × ℕ × ℕ → Fraction)
    (ha : Computable a) (hd : Computable d) (hx : Computable x)
    (he : Computable E) (hp : Computable P)
    (entries : ∀ t i j u v, (Q t).map (Matrix.single i j 1) u v =
      ((E (t, ((e t).symm i).val, ((f t).symm u).val, ((e t).symm j).val,
        ((f t).symm v).val)).rat : ℂ))
    (pass : ∀ t i j, (∑ y, (M t).map (Matrix.single i j 1) y y * ((T t).table y : ℂ)) =
      ((P (t, ((e t).symm i).val, ((e t).symm j).val)).rat : ℂ)) :
    ∃ L : α → Noncomputability.Channel, Described L ∧
      ∀ t, ∃ (g : Fin (L t).input ≃ A t) (h : Fin (L t).output ≃ Bool × D t × Word (W t)),
        ∀ i j u v, (L t).kraus.map (Matrix.single i j 1) u v =
          (N t).map (Matrix.single (g i) (g j) 1) (h u) (h v) := by
  let k (t : α) := 2 ^ W t
  have hW := (replacementWidth_rec.to_comp.comp hx hd).of_eq fun t => (width t).symm
  have hk : Computable k := Binary.pow_rec.to_comp.comp (Computable.const 2) hW
  have size := Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp hd hk)
  let pack (t : α) : Bool × D t × Word (W t) ≃ Fin (2 * (d t * k t)) :=
    (finTwoEquiv.symm.prodCongr (((f t).symm.prodCongr (Binary.wordEquiv (W t))).trans
      finProdFinEquiv)).trans finProdFinEquiv
  obtain ⟨code,comp,value⟩ := named_siteTable hd hk he hp
  refine number_family N a _ e (fun t => (pack t).symm) code ha size comp ?_
  rintro t i j ⟨s,u,b⟩ ⟨r,v,c⟩
  have old (y : D t) : ((f t).symm y).val = 0 ↔ y = z t := by
    rw [← hz t, Fin.val_inj, (f t).symm.injective.eq_iff]
  have blank (y : Word (W t)) : (Binary.wordEquiv (W t) y).val = 0 ↔ y = 0 := by
    rw [← Binary.wordEquiv_zero (W t), Fin.val_inj, (Binary.wordEquiv (W t)).injective.eq_iff]
  have fresh := word_response (rule t) i j _ (pass t i j) b c
  rw [← Complex.ofReal_ratCast, ← Fraction.val, value]
  simp only [siteTable, pack, Equiv.symm_symm, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map, k, left_digit, right_digit]
  rw [flags t i j s r]
  cases s <;> cases r <;>
    simp [siteEntry, show (finTwoEquiv.symm false).val = 0 by rfl,
      show (finTwoEquiv.symm true).val = 1 by rfl, (pad t).1, (pad t).2, toss,
      entries, fresh, old, blank, Fraction.val, Fin.val_inj, apply_ite Complex.ofReal]

end
end Noncomputability.Sampling
end

/- Noncomputability.AcrossPower -/
section
namespace Noncomputability.Sampling
open Nonadditivity Entropy Channels FlagEntropy RegularizedHolevo Finset
open scoped Classical Matrix Kronecker
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

open Sharing

private theorem power_units (N : Noncomputability.Channel) (m : ℕ)
    (i j : Fin (m+1) → Fin N.input) (u v : Fin (m+1) → Fin N.output) :
    (positiveTensorPower N.kraus m).map
      (Matrix.single (tensorCoordinates _ m i) (tensorCoordinates _ m j) 1)
      (tensorCoordinates _ m u) (tensorCoordinates _ m v) =
      ∏ t, N.kraus.map (Matrix.single (i t) (j t) 1) (u t) (v t) := by
  induction m with
  | zero =>
    rw [Fin.prod_univ_one]
    rfl
  | succ m ih =>
    have prev := ih (fun t => i t.castSucc) (fun t => j t.castSucc)
      (fun t => u t.castSucc) (fun t => v t.castSucc)
    rw [Fin.prod_univ_castSucc, ← prev]
    have split := (positiveTensorPower N.kraus m).tensor_map N.kraus
      (Matrix.single (tensorCoordinates _ m (fun t => i t.castSucc))
        (tensorCoordinates _ m (fun t => j t.castSucc)) 1)
      (Matrix.single (i (Fin.last _)) (j (Fin.last _)) 1)
    rw [Matrix.single_kronecker_single, one_mul] at split
    exact congrArg (fun M => M (tensorCoordinates _ (m+1) u) (tensorCoordinates _ (m+1) v)) split

private theorem aligned_entropy {I O K A B : Type} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (M : KrausChannel I O K) (e : I ≃ A) (f : O ≃ B) (L : QIT.Channel A B)
    (unit : ∀ i j u v, M.map (Matrix.single i j 1) u v =
      L.map (Matrix.single (e i) (e j) 1) (f u) (f v))
    (τ : DensityMatrix I) :
    (toState (M.output τ)).vonNeumann = (L.applyState ((toState τ).reindex e)).vonNeumann := by
  rw [← QIT.State.vonNeumann_reindex (toState (M.output τ)) f]
  apply congrArg QIT.State.vonNeumann
  apply QIT.State.ext
  ext u v : 1
  change M.linearMap τ.matrix (f.symm u) (f.symm v) =
    L.map ((toState τ).reindex e).matrix u v
  rw [QIT.MatrixMap.map_eq_sum_single M.linearMap, QIT.MatrixMap.map_eq_sum_single L.map]
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun j => ?_
  change τ.matrix i j • M.map (Matrix.single i j 1) (f.symm u) (f.symm v) =
    τ.matrix (e.symm (e i)) (e.symm (e j)) • L.map (Matrix.single (e i) (e j) 1) u v
  rw [unit, f.apply_symm_apply, f.apply_symm_apply, e.symm_apply_apply, e.symm_apply_apply]

theorem across_power {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Noncomputability.Channel) (e : Fin N.input ≃ A) (f : Fin N.output ≃ B)
    (L : QIT.Channel A B)
    (unit : ∀ i j u v, N.kraus.map (Matrix.single i j 1) u v =
      L.map (Matrix.single (e i) (e j) 1) (f u) (f v)) (m : ℕ) :
    ∃ g : N.BlockInput m ≃ (Fin (m+1) → A),
      ∀ L' : QIT.Channel (Fin (m+1) → A) (Fin (m+1) → B),
      Across (fun _ => L) L' → ∀ τ : DensityMatrix (N.BlockInput m),
      (toState ((positiveTensorPower N.kraus m).output τ)).vonNeumann =
        (L'.applyState ((toState τ).reindex g)).vonNeumann := by
  let g := (tensorCoordinates (Fin N.input) m).symm.trans (Equiv.piCongrRight fun _ => e)
  let h := (tensorCoordinates (Fin N.output) m).symm.trans (Equiv.piCongrRight fun _ => f)
  refine ⟨g, fun L' block τ => aligned_entropy (positiveTensorPower N.kraus m) g h L' ?_ τ⟩
  intro i j u v
  rw [block]
  have eq := power_units N m ((tensorCoordinates _ m).symm i) ((tensorCoordinates _ m).symm j)
    ((tensorCoordinates _ m).symm u) ((tensorCoordinates _ m).symm v)
  simp only [Equiv.apply_symm_apply, unit] at eq
  exact eq

end Noncomputability.Sampling
end

/- Noncomputability.ReadEffectsModel -/
section
/-! # Classical records and a measurement of the remaining register -/

noncomputable section
namespace Noncomputability.Sampling
open Control ReferencePurity Finset
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

variable {A B Z W G : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] [Fintype G]

/-- The actual channel Φ returns a classical report Z and a residual
register B. Only the analysis applies Γ to B. The effects P describe
the joint statistics of the report and the auxiliary observation. -/
structure ReadsEffects (P : G → QIT.CMatrix A) (f : G → Z × W)
    (Φ : QIT.Channel A (Z × B)) (Γ : QIT.Channel B W) : Prop where
  classicalPart : ∀ (i j : A) (z z' : Z), z ≠ z' →
    block (Φ.map (Matrix.single i j 1)) z z' = 0
  observed : ∀ (i j : A) (z : Z) (w : W),
    Γ.map (block (Φ.map (Matrix.single i j 1)) z z) w w =
      ∑ x, if f x = (z,w) then P x j i else 0

variable {n : ℕ} {X R T V H : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype H]

/-- Tensor product in the specified input and output coordinates. -/
def Along (e : X ≃ (Fin n → A)) (d : T ≃ (Fin n → Z))
    (Φ : Fin n → QIT.Channel A Z) (Ψ : QIT.Channel X T) : Prop :=
  ∀ (i j : X) (u v : T), Ψ.map (Matrix.single i j 1) u v =
    ∏ a, (Φ a).map (Matrix.single (e i a) (e j a) 1) (d u a) (d v a)

def pairRows (d : T ≃ (Fin n → Z)) (r : R ≃ (Fin n → B)) :
    T × R ≃ (Fin n → Z × B) where
  toFun y i := (d y.1 i,r y.2 i)
  invFun y := (d.symm fun i => (y i).1,r.symm fun i => (y i).2)
  left_inv y := by simp
  right_inv y := by funext i; simp

end Noncomputability.Sampling
end
end

/- Noncomputability.SwitchEntropyModel -/
section
/-! # The switched excess before first-port activation

Average over the fair choice of first mask at a fixed second noise group.
The second mask is replaced on a random set of ports. Its original flag
is sampled independently of the switches and the replacements.
-/
noncomputable section
namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset Switching
open scoped Classical

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b m : ℕ} (U V : Dual d → unitary (Register b m))

def fairFirst (τ : QIT.State (PairRows b m)) : ℝ :=
  (∑ S : Finset Ω, (twirlState U (forget d S) τ).vonNeumann) /
    (Fintype.card (Finset Ω) : ℝ)

def responseMean (ρ : QIT.State (PairRows b m)) (K : AddSubgroup (Dual d)) : ℝ :=
  fairFirst d U ((twirlState V K ρ).reindex (Equiv.prodComm _ _))

variable (n : ℕ) {p : ℝ} (w : Law n p)
    (A : Dual (portWidths d n) → unitary (Register b m))
    (ρ : QIT.State (PairRows b m))

def switchedExcess (h : Fin n → Flag d) : ℝ :=
  let D := portWidths d n
  (∑ g, weight D g * ∑ S, w.mass S *
    responseMean D A A ρ (erase D (flagEquiv d n (patch ((flagEquiv d n).symm g) h S)))) -
    3 * (width D univ : ℝ) / 2

end Noncomputability.Mask
end
end

/- Noncomputability.SwitchedPortModel -/
section
/-! # Public flags of the switched second channel

Preassign the ordinary flag and the replacement type independently.
The first bit determines which mask is used. Retaining the unused
randomness in the flag leaves the conditional entropy average unchanged.
-/
noncomputable section
namespace Noncomputability.Mask
open Finset RealPauli
variable {Ω : Type} (d : Ω → ℕ)

abbrev SwitchFlag := (Bool × Fin 3) × Flag d

def choice (R : Fin 3 → Flag d) (u : SwitchFlag d) : Flag d :=
  if u.1.1 then R u.1.2 else u.2

variable [Fintype Ω] [DecidableEq Ω]

def switchWeight (p : ℝ) (u : SwitchFlag d) : ℝ :=
  ((if u.1.1 then p else 1-p) / 3) * weight d u.2

def productExcess (n : ℕ) {b m : ℕ} (p : ℝ) (R : Fin 3 → Flag d)
    (A : Dual (portWidths d n) → unitary (Register b m)) (ρ : QIT.State (PairRows b m)) : ℝ :=
  let D := portWidths d n
  (∑ u : Fin n → SwitchFlag d, (∏ j, switchWeight d p (u j)) *
    responseMean D A A ρ (erase D (flagEquiv d n (choice d R ∘ u)))) -
    3 * (width D univ : ℝ) / 2

end Noncomputability.Mask
end
end

/- Noncomputability.CycleModel -/
section
/-! # The switched output and the output common to three cyclic variants

On switched ports take the sum of the three noise subgroups. This retains
the intersection of the three label spaces. On the remaining ports keep
the original mask. All expressions are mean entropies conditional on flags.
-/
noncomputable section
namespace Noncomputability.Mask
open RealPauli ReferencePurity Switching Finset
open scoped Classical

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    (p : ℝ) (R : Fin 3 → Flag d)

def joinedNoise (g : Flag (portWidths d n)) (S : Finset (Fin n)) :=
  bundle d (patch (fun j => erase d ((flagEquiv d n).symm g j))
    (fun _ => erase d (R 0) ⊔ erase d (R 1) ⊔ erase d (R 2)) S)

def joinedMean (F : AddSubgroup (Dual (portWidths d n)) → ℝ) : ℝ :=
  ∑ g, weight (portWidths d n) g * ∑ S : Finset (Fin n),
    (∏ j, if j ∈ S then p else 1-p) * F (joinedNoise d n R g S)

def switchMean (F : AddSubgroup (Dual (portWidths d n)) → ℝ) : ℝ :=
  ∑ u : Fin n → SwitchFlag d, (∏ j, switchWeight d p (u j)) *
    F (erase (portWidths d n) (flagEquiv d n (choice d R ∘ u)))

variable {b m : ℕ} (A : Dual (portWidths d n) → unitary (Register b m))
    (ρ : QIT.State (Survival.Rows b m))

def switchEntropy : ℝ :=
  switchMean d n p R fun H =>
    (twirlState A H (ρ.reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann

def joinedEntropy : ℝ :=
  joinedMean d n p R fun H =>
    (twirlState A H (ρ.reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann

end Noncomputability.Mask
end
end

/- Noncomputability.NumberedFilterModel -/
section
/-! # Finite channel coordinates for a flagged register

The register word is the low output digit. The high digit is the public
flag. The environment numbering has no effect on the channel entries.
-/

noncomputable section
namespace Noncomputability.Mask
open Nonadditivity Channels Sharing

variable {F K : Type} [Fintype F] [DecidableEq F] [Fintype K] {b m : ℕ}
    (p : FlagLaw F) (T : F → KrausChannel (Survival.Rows b m) (Survival.Rows b m) K)

def numberedFlag : Channel where
  input := 2^(b*m)
  output := Fintype.card F * 2^(b*m)
  env := Fintype.card (F × K)
  input_pos := pow_pos (by decide) _
  output_pos := by
    haveI := p.nonempty
    exact Nat.mul_pos Fintype.card_pos (pow_pos (by decide) _)
  kraus := ((flagged p T).reindex (Binary.rowsEquiv b m)
    (((Fintype.equivFin F).prodCongr (Binary.rowsEquiv b m)).trans finProdFinEquiv)).reindexKraus
      (Fintype.equivFin _)

/-- Undo the numbering on all three registers, including the environment. -/
def numbered_flag_relabel : Channel.Relabel (numberedFlag p T).kraus (flagged p T) where
  input := (Binary.rowsEquiv b m).symm
  output := (((Fintype.equivFin F).prodCongr (Binary.rowsEquiv b m)).trans finProdFinEquiv).symm
  env := (Fintype.equivFin _).symm
  eq _ _ _ := rfl

end Noncomputability.Mask
end
end

/- Noncomputability.VariableFilterModel -/
section
/-! # Numbering a public channel with a prescribed flag order -/

noncomputable section
namespace Noncomputability.Mask
open Nonadditivity Channels Sharing

variable {F K : Type} [Fintype F] [DecidableEq F] [Fintype K] {b m : ℕ}
    (E : F ≃ Fin (Fintype.card F)) (p : FlagLaw F)
    (T : F → KrausChannel (Survival.Rows b m) (Survival.Rows b m) K)

/-- The public flag is the high output digit, in the order specified by E. -/
def indexedFlag : Channel where
  input := 2^(b*m)
  output := Fintype.card F * 2^(b*m)
  env := Fintype.card (F × K)
  input_pos := pow_pos (by decide) _
  output_pos := by
    haveI := p.nonempty
    exact Nat.mul_pos Fintype.card_pos (pow_pos (by decide) _)
  kraus := ((flagged p T).reindex (Binary.rowsEquiv b m)
    ((E.prodCongr (Binary.rowsEquiv b m)).trans finProdFinEquiv)).reindexKraus
      (Fintype.equivFin _)

/-- Recover the original flagged channel by undoing the three enumerations. -/
def indexed_flag_relabel : Channel.Relabel (indexedFlag E p T).kraus (flagged p T) where
  input := (Binary.rowsEquiv b m).symm
  output := ((E.prodCongr (Binary.rowsEquiv b m)).trans finProdFinEquiv).symm
  env := (Fintype.equivFin _).symm
  eq _ _ _ := rfl

end Noncomputability.Mask
end
end

/- Noncomputability.SwitchChannelsModel -/
section
/-! # The channels used in the switching comparison

The first port still uses the fair mask. The second uses either the
ordinary channel or its switched version. A single set of displacement
operators implements all three. Each output includes its public flag.
-/
noncomputable section
namespace Noncomputability.Layout
open Nonadditivity Channels Graph RandomPair Sharing
open scoped Classical
set_option synthInstance.maxSize 8192

abbrev OnePort (b : ℕ) := KrausChannel (Survival.Rows (total b) 1)
  (Survival.Rows (total b) 1) (Mask.Dual (widths b))

structure Ports (b : ℕ) where
  control : Fin 5 → Change (V b)
  helper : Fin 56 → Change (V b)
  U : Mask.Dual (widths b) → unitary (RealPauli.Register (total b) 1)
  R : Fin 3 → Mask.Flag (widths b)
  P : Finset Site → OnePort b
  Q : Mask.Flag (widths b) → OnePort b
  T : Mask.SwitchFlag (widths b) → OnePort b
  fair : FlagLaw (Finset Site)
  ordinary : FlagLaw (Mask.Flag (widths b))
  switched : FlagLaw (Mask.SwitchFlag (widths b))
  orderQ : Mask.Flag (widths b) ≃ Fin (Fintype.card (Mask.Flag (widths b)))
  orderT : Mask.SwitchFlag (widths b) ≃ Fin (Fintype.card (Mask.SwitchFlag (widths b)))

namespace Ports
variable {b : ℕ} (C : Ports b)

/-- Tests on the actual physical label map and on all three branch families. -/
structure Valid (p : ℝ) : Prop where
  first : C.control 0 = LinearEquiv.refl _ _
  expand : Expander.Expands C.control
  one : ∀ i, Mask.nullity (widths b) (physical C.control C.helper) {i} = 0
  small : ∀ S, Mask.nullity (widths b) (physical C.control C.helper) S < 162
  signs : Mask.ActsBySigns (widths b) (physical C.control C.helper) C.U
  retained : ∀ t i, Mask.retained (C.R t i) = Graph.switch b t i
  probP : ∀ S, C.fair.weight S = (Fintype.card (Finset Site) : ℝ)⁻¹
  probQ : ∀ g, C.ordinary.weight g = Mask.weight (widths b) g
  probT : ∀ u, C.switched.weight u = Mask.switchWeight (widths b) p u
  mapP : ∀ S X, (C.P S).map X = (KrausChannel.uniformUnitary
    (fun a : Mask.forget (widths b) S => C.U a.val)).map X
  mapQ : ∀ g X, (C.Q g).map X = (KrausChannel.uniformUnitary
    (fun a : Mask.erase (widths b) g => C.U a.val)).map X
  mapT : ∀ u X, (C.T u).map X = (KrausChannel.uniformUnitary
    (fun a : Mask.erase (widths b) (Mask.choice (widths b) C.R u) => C.U a.val)).map X

/-- A layout code and three unnormalized Choi matrices in input-output order. -/
def DescribedBy (k : ℕ) (s₁ s₂ s₃ : MatrixCode) : Prop :=
  Encodes b k C.control C.helper ∧
  Noncomputability.Encodes s₁ (Mask.numberedFlag C.fair C.P) ∧
  Noncomputability.Encodes s₂ (Mask.indexedFlag C.orderQ C.ordinary C.Q) ∧
  Noncomputability.Encodes s₃ (Mask.indexedFlag C.orderT C.switched C.T)

end Ports
end Noncomputability.Layout
end
end

/- Noncomputability.PortProductModel -/
section
/-! # Tensor product channels in prescribed input and output coordinates -/

noncomputable section
namespace Noncomputability.Mask
open Nonadditivity Channels Finset
open scoped Matrix

variable {n : ℕ} {A B X Y K : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [Fintype X] [DecidableEq X] [Fintype Y] [Fintype K]

/-- The channel on each port may depend on the port. The environmental
index records the entire tuple of local Kraus indices. -/
def productAlong (e : X ≃ (Fin n → A)) (f : Y ≃ (Fin n → B))
    (N : Fin n → KrausChannel A B K) : KrausChannel X Y (Fin n → K) where
  kraus k := Matrix.of fun x y => ∏ j, (N j).kraus (k j) (f x j) (e y j)
  complete := by
    ext x y : 1
    let G (j : Fin n) (k : K) :=
      (((N j).kraus k)ᴴ * (N j).kraus k) (e x j) (e y j)
    have unit (j : Fin n) : (∑ k, G j k) = if e x j = e y j then 1 else 0 := by
      unfold G
      rw [← Matrix.sum_apply, (N j).complete, Matrix.one_apply]
    rw [Matrix.sum_apply]
    calc
      _ = ∑ k : Fin n → K, ∏ j, G j (k j) := by
        refine sum_congr rfl fun k _ => ?_
        simp only [G, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod, ← prod_mul_distrib]
        rw [Fintype.prod_sum]
        exact f.sum_comp (fun z => ∏ j, star ((N j).kraus (k j) (z j) (e x j)) *
          (N j).kraus (k j) (z j) (e y j))
      _ = _ := by
        rw [← Fintype.prod_sum G]
        simp only [unit, Fintype.prod_ite_zero, prod_const_one, ← funext_iff,
          e.injective.eq_iff, Matrix.one_apply]

end Noncomputability.Mask
end
end

/- Noncomputability.BlockActionModel -/
section
/-! # Public flags of a physical tensor product

The output of each use consists of a flag and a row. Group the flags
together and concatenate the rows in the basis used for the entropy
bounds. The test below specifies every matrix entry on arbitrary inputs.
-/
noncomputable section
namespace Noncomputability.Mask
open Nonadditivity Channels RealPauli Sharing Survival
open scoped Classical
set_option synthInstance.maxSize 8192

def splitPorts (b n : ℕ) : Rows (b*n) 1 ≃ (Fin n → Rows b 1) where
  toFun x j _ := (flatRows b n).symm x j
  invFun y := flatRows b n (fun j => y j 0)
  left_inv x := (flatRows b n).apply_symm_apply x
  right_inv y := by
    funext j k
    change (flatRows b n).symm (flatRows b n (fun i => y i 0)) j = y j k
    rw [AddEquiv.symm_apply_apply, Fin.eq_zero k]

variable {F K : Type} [Fintype F] [DecidableEq F] [Fintype K] {b : ℕ}
    (p : FlagLaw F) (T : F → KrausChannel (Rows b 1) (Rows b 1) K)

def publicPower (n : ℕ) :=
  productAlong (splitPorts b n) (((Equiv.refl (Fin n → F)).prodCongr
    (splitPorts b n)).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm)
    (fun _ => flagged p T)

variable {Ω σ : Type} [Fintype Ω] [DecidableEq Ω] [DecidableEq σ]

/-- The global flags are in bijection with strings of one-use flags.
The diagonal blocks include their probabilities. Distinct flags have
zero cross terms. The matrix X need not be positive or a product. -/
def BlockAction (d : Ω → ℕ) (n : ℕ) (s : σ → Fin n → F) (prob : σ → ℝ)
    (H : σ → AddSubgroup (Dual (portWidths d n)))
    (V : Dual (portWidths d n) → unitary (Register (b*n) 1)) : Prop :=
  Function.Bijective s ∧ ∀ (i j : σ) (X : Register (b*n) 1) (x y : Rows (b*n) 1),
    (publicPower p T n).map X (s i,x) (s j,y) =
      if i = j then (prob i : ℂ) *
        (KrausChannel.uniformUnitary (fun a : H i => V a.val)).map X x y
      else 0

end Noncomputability.Mask
end
end

/- Noncomputability.SwitchProfileModel -/
section
/-! # Entropy profile before activation of the first ports -/
noncomputable section
namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) (n : ℕ)
    {b m : ℕ} (p : ℝ) (R : Fin 3 → Flag d)
    (A : Dual (portWidths d n) → unitary (Register b m)) (ρ : QIT.State (PairRows b m))

/-- The first retained set is fixed. Average the joint entropy over
the independent public flags on the second side. -/
def switchProfile (S : Finset (Fin n × Ω)) : ℝ :=
  let D := portWidths d n
  (∑ u : Fin n → SwitchFlag d, (∏ j, switchWeight d p (u j)) *
      (twirlState A (forget D S) (afterSecond D A ρ (flagEquiv d n (choice d R ∘ u)))).vonNeumann)
    - 2 * (width D univ : ℝ) + width D S

end Noncomputability.Mask
end
end

/- Noncomputability.SwitchBoundsModel -/
section
/-! # All-blocklength bounds for a specified triple of channels -/
noncomputable section
namespace Noncomputability.Layout.Ports
open Nonadditivity Channels FlagEntropy Entropy Graph Sharing RealPauli Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {b : ℕ} (C : Ports b)

/-- The channel conditional on a string of public switch flags. -/
def branch (n : ℕ) (u : Fin n → Mask.SwitchFlag (widths b)) :=
  Mask.productAlong (Mask.splitPorts (total b) n) (Mask.splitPorts (total b) n) (C.T ∘ u)

/-- Average the branch entropies in bits, with the same distribution for
the receiver and the environment. The input may be mixed. -/
def OutputBounds (p : ℝ) (n : ℕ) : Prop :=
  ∀ σ : DensityMatrix (Survival.Rows (total b*n) 1),
    let D := ((total b*n : ℕ) : ℝ)
    let lower := D - p*(D - σ.vonNeumann / Real.log 2) - 180*(1-p)*n
    (lower ≤ ∑ u, (∏ j, Mask.switchWeight (widths b) p (u j)) *
      (((C.branch n u).output σ).vonNeumann / Real.log 2)) ∧
    (lower ≤ ∑ u, (∏ j, Mask.switchWeight (widths b) p (u j)) *
      (((C.branch n u).complementary.output σ).vonNeumann / Real.log 2))

/-- No tensor factorization is assumed for the vector on the two arrays.
The profile is measured before activating any readout. -/
def PairBounds (p : ℝ) (n : ℕ)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1)) : Prop :=
  ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1),
    let ρ := toState (pureState v hv)
    let Δ := ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann
    let G := Mask.pairedExcess (Mask.portWidths (widths b) n) A A ρ
    let H := Mask.productExcess (widths b) n p C.R A ρ
    let f := Mask.switchProfile (widths b) n p C.R A ρ
    let K := p*Δ + 180*(1-p)*n
    (-300*n ≤ G) ∧ Δ ≤ 17090328*(G + 345*n) ∧
    (1-2*p)*G - 3*p*Δ/2 - 60*p*n ≤ H ∧
    9/10*(G + 345*n) + 630*p*n ≤ H + 345*n ∧
    9*Δ ≤ 10*17090328*(H + 345*n) ∧
    -K ≤ f ∅ ∧ -K ≤ f univ ∧
    (∀ U W, Disjoint U W → f U + f W - f (U ∪ W) - f ∅ ≤ 4*(H + K)) ∧
    ∀ w : Switching.Law n (3/5),
      (2/5)*H - (3/5)*K ≤
        (∑ S, ∑ U, w.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Site))

/-- The three actual channel powers and both entropy estimates use
one array of displacements at each length. -/
def Bounds (p : ℝ) : Prop :=
  ∀ n : ℕ, let d := Mask.portWidths (widths b) n
           let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
    ∃ A : Mask.Dual d → unitary (Register (total b*n) 1),
      Mask.ActsBySigns d e A ∧
      Mask.BlockAction C.fair C.P (widths b) n Mask.portSet
        (fun _ => (Fintype.card (Finset (Fin n × Site)) : ℝ)⁻¹) (Mask.forget d) A ∧
      Mask.BlockAction C.ordinary C.Q (widths b) n (Mask.flagEquiv (widths b) n).symm
        (Mask.weight d) (Mask.erase d) A ∧
      Mask.BlockAction C.switched C.T (widths b) n id
        (fun u => ∏ j, Mask.switchWeight (widths b) p (u j))
        (fun u => Mask.erase d (Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u))) A ∧
      C.OutputBounds p n ∧ C.PairBounds p n A

end Noncomputability.Layout.Ports
end
end

/- Noncomputability.CycleBoundsModel -/
section
/-! # Conditional entropy of the computably specified switched channel -/
noncomputable section
namespace Noncomputability.Layout.Ports
open Nonadditivity Channels Graph RealPauli
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {b : ℕ} (C : Ports b)

/-- The average is over strings of the actual public flags. -/
def meanOutput (n : ℕ) (ρ : QIT.State (Survival.Rows (total b*n) 1)) : ℝ :=
  ∑ u, (∏ j, C.switched.weight (u j)) *
    (((C.branch n u).output (Purity.density ρ)).vonNeumann / Real.log 2)

/-- The same channel power is used for every finite ensemble. The
three variants intersect on the selected payload shifts. Their ordinary
masks on the other ports remain in the entropy on the right. -/
def Information (p : ℝ) : Prop :=
  ∀ n : ℕ, let d := Mask.portWidths (widths b) n
           let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
    ∃ A : Mask.Dual d → unitary (Register (total b*n) 1),
      Mask.ActsBySigns d e A ∧
      (∀ f, (A (Mask.portSum (widths b) n f)).val = Mask.portMatrix (widths b) n C.U f) ∧
      (∀ ρ, Mask.switchEntropy (widths b) n p C.R A ρ = C.meanOutput n ρ) ∧
      (∀ g S f, Mask.portSum (widths b) n f ∈ Mask.joinedNoise (widths b) n C.R g S ↔
        ∀ j, if j ∈ S then ∀ v, f j (payload (v,0)) = 0
          else f j ∈ Mask.erase (widths b) ((Mask.flagEquiv (widths b) n).symm g j)) ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : QIT.Ensemble ι (Survival.Rows (total b*n) 1)),
        let D := ((total b*n : ℕ) : ℝ)
        let Δ := D - E.averageState.vonNeumann
        let I := C.meanOutput n E.averageState - ∑ x, (E.probs x : ℝ) * C.meanOutput n (E.states x)
        let H := -(∑ x, QIT.xlog2 (E.probs x : ℝ))
        I ≤ p*(Δ+H) + (1-p)*(180*n) ∧
        3*I - 2*p*(Δ+H) - 2*(1-p)*(180*n) ≤
          D - ∑ x, (E.probs x : ℝ) * Mask.joinedEntropy (widths b) n p C.R A (E.states x)

end Noncomputability.Layout.Ports
end
end

/- Noncomputability.HistoryModel -/
section
/-! # The two control measurements at a fixed history -/
noncomputable section
namespace Noncomputability.Control

open Sharing RandomPair
open scoped Matrix
variable {r : ℕ}

/-- The setting is fair conditional on the earlier outcomes. -/
def outcome (ρ : QIT.State (Word r)) (basis : Bool) (x : Word r) : ℝ :=
  if basis then (ρ.matrix x x).re else ((walsh r * ρ.matrix * (walsh r)ᴴ) x x).re

def meanEntropy (ρ : QIT.State (Word r)) : ℝ :=
  (∑ a : Bool, -(∑ x, QIT.xlog2 (outcome ρ a x))) / 2

/-- Sum the costs of the five observed quotients, averaged over the two settings. -/
def quotientCost (L : Fin 5 → Change (Word r)) (U : Submodule (ZMod 2) (Word r))
    (ρ : QIT.State (Word r)) : ℝ :=
  (∑ a : Bool, ∑ k, quotientH U (outcome ρ a ∘ (L k).symm)) / 2

end Noncomputability.Control
end
end

/- Noncomputability.CorrelationModel -/
section
/-! # Joint observations given the history and the sum W -/
noncomputable section
namespace Noncomputability.Control
open Sharing RandomPair

variable {r : ℕ}
abbrev Joint (r : ℕ) := Bool → Word r × Word r → ℝ

/-- The X marginal and the premeasurement state of Y are fixed before the
current basis is chosen. A coupling may depend on the basis. -/
structure Compatible (p : Word r → ℝ) (ρ : QIT.State (Word r)) (P : Joint r) : Prop where
  nonneg : ∀ a z, 0 ≤ P a z
  left : ∀ a x, ∑ y, P a (x,y) = p x
  right : ∀ a y, ∑ x, P a (x,y) = outcome ρ a y

/-- Mutual information of X + L Y with Y, in bits. -/
def sumInfo (L : Change (Word r)) (P : Word r × Word r → ℝ) : ℝ :=
  bits (fun s => ∑ y, P (s - L y, y)) - bits P + bits (fun y => ∑ x, P (x,y))

def totalInfo (L : Fin 5 → Change (Word r)) (P : Joint r) : ℝ :=
  (∑ a : Bool, ∑ k, sumInfo (L k) (P a)) / 2

end Noncomputability.Control
end
end

/- Noncomputability.AverageModel -/
section
/-! # Entropies and mixtures of conditional joint laws -/
noncomputable section
namespace Noncomputability.Control
open Sharing RandomPair

variable {r : ℕ}

def jointBits (P : Joint r) : ℝ :=
  (∑ a, bits (P a)) / 2

def yBits (P : Joint r) : ℝ :=
  (∑ a, bits (fun y => ∑ x, P a (x,y))) / 2

def sumBits (L : Fin 5 → Change (Word r)) (P : Joint r) : ℝ :=
  (∑ a : Bool, ∑ k, bits (fun s => ∑ y, P a (s - L k y, y))) / 2

def mix {F : Type} [Fintype F] (q : F → ℝ) (P : F → Joint r) : Joint r :=
  fun a z => ∑ w, q w * P w a z

end Noncomputability.Control
end
end

/- Noncomputability.RecordModel -/
section
/-! # One control record and its nine observations -/
noncomputable section
namespace Noncomputability.Control
open Sharing RandomPair

/-- We store (W,X,Y) with W = X + Z. This is a bijective change of coordinates. -/
abbrev Record (r : ℕ) := Word r × Word r × Word r

variable {r : ℕ}

def readX (t : Record r) := t.2.1
def readY (t : Record r) := t.2.2
def readZ (t : Record r) := t.1 - t.2.1
def readW (t : Record r) := t.1
def readSum (L : Change (Word r)) (t : Record r) := t.2.1 + L t.2.2

/-- A conditional law for each current Y basis, with the history fixed. -/
def recordLaw (q : Word r → ℝ) (P : Word r → Joint r) (a : Bool) (t : Record r) : ℝ :=
  q t.1 * P t.1 a t.2

/-- Histories need not have positive probability. A law can be chosen
arbitrarily on an unused history provided these identities hold. -/
structure Port (r : ℕ) where
  q : Word r → ℝ
  p : Word r → Word r → ℝ
  ρ : Word r → QIT.State (Word r)
  P : Word r → Joint r
  hq : ∀ w, 0 ≤ q w
  one : ∑ w, q w = 1
  hp : ∀ w x, 0 ≤ p w x
  norm : ∀ w, ∑ x, p w x = 1
  joint : ∀ w, Compatible (p w) (ρ w) (P w)

end Noncomputability.Control
end
end

/- Noncomputability.ProcessModel -/
section
/-!
# Finite control processes

The most recent entry has index zero. A setting string specifies all
Y bases, with X and Z settings fixed. A prefix law is unaffected by
the settings at later ports. The next conditional state is fixed
before choosing the new basis.
-/
noncomputable section
namespace Noncomputability.Control
open Sharing RandomPair

abbrev Past (r n : ℕ) := Fin n → Record r

structure Process (r N : ℕ) where
  prob : ∀ n, (Fin n → Bool) → Past r n → ℝ
  nonneg : ∀ n, n ≤ N → ∀ a t, 0 ≤ prob n a t
  mass : ∀ n, n ≤ N → ∀ a, ∑ t, prob n a t = 1
  next : ∀ n, n < N → ∀ a : Fin n → Bool, ∃ v : Past r n → Port r,
    ∀ b t c, prob (n+1) (Fin.cons b a) (Fin.cons c t) =
      prob n a t * recordLaw (v t).q (v t).P b c

variable {r n : ℕ}

def observed (p : Past r n → ℝ) (f : Record r → Word r) : ℝ :=
  bits (law p (fun t i => f (t i)))

def arrayScore (L : Fin 5 → Change (Word r)) (p : Past r n → ℝ) : ℝ :=
  1340 * (observed p readX + observed p readZ) + 1407 * observed p readW +
  2067 * observed p readY + 16 * (∑ k, observed p (readSum (L k))) - 2077 * bits p

def portScore (L : Fin 5 → Change (Word r)) (p : Record r → ℝ) : ℝ :=
  1340 * (bits (law p readX) + bits (law p readZ)) + 1407 * bits (law p readW) +
  2067 * bits (law p readY) + 16 * (∑ k, bits (law p (readSum (L k)))) - 2077 * bits p

end Noncomputability.Control
end
end

/- Noncomputability.WaveModel -/
section
/-! # Computational and Walsh readout of a joint vector

The two fixed measurement bases are absorbed into the coefficients.
The unused coordinate E may include a reference of arbitrary dimension.
The three recorded coordinates are W = X + Z, X and Y.
-/
noncomputable section
namespace Noncomputability.Control
open Sharing
open scoped Matrix

variable {r n : ℕ}

def basisGate (r : ℕ) (a : Bool) : Matrix (Word r) (Word r) ℂ :=
  if a then 1 else walsh r

/-- Act on the Y letters by the tensor product of the specified basis changes. -/
def amplitude (a : Fin n → Bool) (ψ : Past r n → ℂ) (t : Past r n) : ℂ :=
  ∑ i : Fin n → Word r, (∏ j, basisGate r (a j) (t j).2.2 (i j)) *
    ψ (fun j => ((t j).1,(t j).2.1,i j))

variable {E : Type} [Fintype E]

def born (ψ : E → Past r n → ℂ) (a : Fin n → Bool) (t : Past r n) : ℝ :=
  ∑ e, Complex.normSq (amplitude a (ψ e) t)

def branchMass (φ : E → Record r → ℂ) : ℝ :=
  ∑ e, ∑ t, Complex.normSq (φ e t)

def branchRead (φ : E → Record r → ℂ) (b : Bool) (t : Record r) : ℝ :=
  ∑ e, Complex.normSq (∑ i, basisGate r b t.2.2 i * φ e (t.1,t.2.1,i))

def slice (ψ : E → Past r (n+1) → ℂ) (z : E × Record r) (t : Past r n) : ℂ :=
  ψ z.1 (Fin.cons z.2 t)

end Noncomputability.Control
end
end

/- Noncomputability.HelperModel -/
section
/-! # Measured correlations for a helper and its graph -/
noncomputable section
namespace Noncomputability.Control
open Sharing

variable {T G : Type} [Fintype T] [Fintype G] [DecidableEq G]

def mutualBits {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (p : T → ℝ) (f : T → A) (g : T → B) : ℝ :=
  bits (law p f) + bits (law p g) - bits (law p (fun t => (f t, g t)))

variable [AddCommGroup G]

/-- R is the invertible phase map in the conjugate measurement.
The first bound uses a control and its commutant. The second uses
a graph and its commutant. -/
def helperBounds (p : T → ℝ) (θ u v : T → G) (R : G ≃ G) (δ : ℝ) : Prop :=
  mutualBits p θ u ≤ δ ∧
  mutualBits p (fun t => θ t + u t) (fun t => (u t, v t + R (θ t))) ≤ δ

/-- Joint outcomes of helper, sum and unused control, respectively. -/
def helperLaw (p : T → ℝ) (u v : T → G) (δ : ℝ) : Prop :=
  ∃ (q : G × G × G → ℝ) (R : G ≃ G),
    (∀ t, 0 ≤ q t) ∧ (∑ t, q t = 1) ∧
    law q Prod.snd = law p (fun t => (u t, v t)) ∧
    helperBounds q Prod.fst (fun t => t.2.1) (fun t => t.2.2) R δ

abbrev BlockWord (r n : ℕ) := Fin n → Word r

def arrayRead {r n : ℕ} (f : Record r → Word r) (t : Past r n) : BlockWord r n :=
  fun i => f (t i)

end Noncomputability.Control
end
end

/- Noncomputability.ReadoutModel -/
section
/-! # Tensor coordinates for reading the controls

D is traced out. E consists of the remaining registers on the same
side as the controls. F is always the first tensor factor of a cut.
-/
noncomputable section
namespace Noncomputability.Control

variable {D E T G K : Type} {r n : ℕ}

/-- Write the joint vector in the requested product basis on Y. -/
def rotated (ψ : D × E → Past r n → ℂ) (a : Fin n → Bool) (d : D) (z : E × Past r n) : ℂ :=
  amplitude a (ψ (d,z.1)) z.2

/-- Split off X when c records X, Z and Y, in that order. -/
def firstCut (E : Type) (c : T ≃ G × G × G) : E × T ≃ G × (G × G × E) where
  toFun z := ((c z.2).1, (c z.2).2.1, (c z.2).2.2, z.1)
  invFun y := (y.2.2.2, c.symm (y.1,y.2.1,y.2.2.1))
  left_inv z := by simp
  right_inv y := by simp

/-- Split off X and Z together. -/
def pairCut (E : Type) (c : T ≃ G × G × G) : E × T ≃ (G × G) × (G × E) where
  toFun z := (((c z.2).1,(c z.2).2.1), (c z.2).2.2, z.1)
  invFun y := (y.2.2, c.symm (y.1.1,y.1.2,y.2.1))
  left_inv z := by simp
  right_inv y := by simp

/-- h selects the helper Θ. c records the sum U, the unused outcome V
in the opposite basis, and a third coordinate completing the bijection.
The new first register is Θ+U. Its complement retains U and V+RΘ. -/
def graphCut [AddCommGroup G] (h : E ≃ G × K) (c : T ≃ G × G × G) (R : G ≃ G) :
    E × T ≃ G × (G × G × G × K) where
  toFun z :=
    let θ := (h z.1).1
    let u := (c z.2).1
    (θ + u, u, (c z.2).2.1 + R θ, (c z.2).2.2, (h z.1).2)
  invFun y :=
    let θ := y.1 - y.2.1
    (h.symm (θ,y.2.2.2.2), c.symm (y.2.1, y.2.2.1 - R θ, y.2.2.2.1))
  left_inv z := by simp
  right_inv y := by simp

end Noncomputability.Control
end
end

/- Noncomputability.RouteModel -/
section
/-! # Reversible coordinates for the measured control arrays

A record stores (W, X, Y), with W = X + Z. For a route the first two
arrays are its sum and unused control. A third array keeps the remaining
information, so the coordinate change is bijective on all records.
-/

noncomputable section
namespace Noncomputability.Control
open Sharing RandomPair Graph

variable {r n : ℕ}

/-- Apply the same bijection to each port, then collect its three columns. -/
private def columns (e : Record r ≃ Record r) :
    Past r n ≃ BlockWord r n × BlockWord r n × BlockWord r n where
  toFun t := (arrayRead (fun z => (e z).1) t, arrayRead (fun z => (e z).2.1) t,
    arrayRead (fun z => (e z).2.2) t)
  invFun z i := e.symm (z.1 i, z.2.1 i, z.2.2 i)
  left_inv t := funext fun i => e.symm_apply_apply (t i)
  right_inv z := by
    ext <;> simp [arrayRead]

/-- Order the three arrays as X, Z, Y to expose the two control cuts. -/
def xyzSplit (r n : ℕ) :
    Past r n ≃ BlockWord r n × BlockWord r n × BlockWord r n :=
  columns {
    toFun := fun t => (readX t, readZ t, readY t)
    invFun := fun z => (z.1 + z.2.1, z.1, z.2.2)
    left_inv := by intro t; simp [readX, readZ, readY]
    right_inv := by intro z; simp [readX, readZ, readY] }

/-- Keep X on the first route, Z on the second, and Y on each of the
five linear routes as the third coordinate. -/
def routeSplit (L : Fin 5 → Change (Word r)) (s : Route) :
    Past r n ≃ BlockWord r n × BlockWord r n × BlockWord r n :=
  match s with
  | .inl a =>
    if a = 0 then
      columns {
        toFun := fun t => (readW t, readY t, readX t)
        invFun := fun z => (z.1, z.2.2, z.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    else
      columns {
        toFun := fun t => (readY t + readZ t, readX t, readZ t)
        invFun := fun z => (z.2.1 + z.2.2, z.2.1, z.1 - z.2.2)
        left_inv := by intro t; simp [readX, readZ, readY]
        right_inv := by intro z; simp [readX, readZ, readY] }
  | .inr k =>
    columns {
      toFun := fun t => (readSum (L k) t, readZ t, readY t)
      invFun := fun z => (z.1 - L k z.2.2 + z.2.1, z.1 - L k z.2.2, z.2.2)
      left_inv := by intro t; simp [readZ, readY, readSum]
      right_inv := by intro z; simp [readZ, readY, readSum] }

end Noncomputability.Control
end
end

/- Noncomputability.HelperSignModel -/
section
/-! # The conjugate observation on the unused control and its helper -/

noncomputable section
namespace Noncomputability.Graph
open RandomPair

/-- The control that supplies v and does not enter the sum u. -/
def unused (r : Route) : Fin 3 :=
  match r with
  | .inl a => if a = 0 then 1 else 0
  | .inr _ => 2

variable {b : ℕ}

/-- A single graph block, expressed in the physical register coordinates. -/
def graphWord (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (i : Fin 56) (a : V b × V b) : Data b :=
  shear (signs L) kind w ((0,0), Pi.single i a)

/-- Probe the unused control in the opposite basis and correct its sign
by a computational measurement on the helper. -/
def corrected (w : Fin 56 → Change (V b)) (i : Fin 56) (p : V b) : Data b :=
  ((probe (helperIndex i).1 (Pi.single (unused (helperIndex i).2) p), 0),
    Pi.single i (0, inverseTranspose (w i) p))

end Noncomputability.Graph
end
end

/- Noncomputability.HelperBasisModel -/
section
/-! # Observables in the target bases of all three controls -/
noncomputable section
namespace Noncomputability.Graph

/-- A phase in each requested basis. Computational bits use the phase
axis and Walsh bits use the shift axis. -/
def readControl {b : ℕ} (basis : Fin 3 → Bool) (z : Fin 3 → V b) : Ctrl b :=
  fun j => if basis j then (0,z j) else (z j,0)

end Noncomputability.Graph
end
end

/- Noncomputability.SelectedModel -/
section
/-! # Selecting one of the 56 physical helpers at each port -/

noncomputable section
namespace Noncomputability.Control
open Sharing RandomPair Graph

variable {r n : ℕ}

abbrev Extra (r n : ℕ) (P : Type) := (Fin n → Fin 56 → Word r) × P

/-- Reverse the basis bit of the unused control before indexing the helper. -/
def selected (basis : Fin n → Fin 3 → Bool) (s : Route) (j : Fin n) : Fin 56 :=
  helperIndex.symm ((fun k => if k = unused s then !(basis j k) else basis j k), s)

abbrev Rest (r : ℕ) (i : Fin n → Fin 56) (P : Type) :=
  ((j : Fin n) → {k : Fin 56 // k ≠ i j} → Word r) × P

/-- Collect the selected helpers into one array, preserving all other labels. -/
def pick (r : ℕ) (P : Type) (i : Fin n → Fin 56) :
    Extra r n P ≃ BlockWord r n × Rest r i P where
  toFun z := (fun j => z.1 j (i j), (fun j k => z.1 j k.1), z.2)
  invFun z := ((fun j k => if h : k = i j then z.1 j else z.2.1 j ⟨k,h⟩), z.2.2)
  left_inv z := by
    refine Prod.ext ?_ rfl
    funext j k
    by_cases h : k = i j <;> simp [h]
  right_inv z := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext j
      simp
    · funext j k
      simp [k.property]

/-- The correction on outcomes is inverse to the change of shift labels. -/
def corrMap (w : Fin 56 → Change (Word r)) (i : Fin n → Fin 56) :
    BlockWord r n ≃ BlockWord r n :=
  Equiv.piCongrRight fun j => (w (i j)).symm.toEquiv

/-- Physical control order is X, Y, Z. -/
def settings (x z a : Fin n → Bool) (j : Fin n) : Fin 3 → Bool := ![x j,a j,z j]

end Noncomputability.Control
end
end

/- Noncomputability.CutSitesModel -/
section
/-! # The control and graph block unions of the measured cuts -/

namespace Noncomputability.Control
open Graph Sharing Finset

/-- Select the same set of control registers at every port. -/
def controlsSites (n : ℕ) (S : Finset (Fin 3)) : Finset (Fin n × Site) :=
  ((univ : Finset (Fin n)) ×ˢ S).image (fun z => (z.1, .inl (.inl z.2)))

/-- Select one graph block per port. The choice may vary with the port. -/
def helperSites {n : ℕ} (i : Fin n → Fin 56) : Finset (Fin n × Site) :=
  univ.image (fun j => (j, .inl (.inr (i j))))

end Noncomputability.Control
end

/- Noncomputability.MoveModel -/
section
/-! # Physical subgroups for the last step of the ordinary mask bound

The character of a Pauli label records its commutation sign with every
other label. Thus a factor acts through the characters of labels on its
sites. Its commutant acts through the characters vanishing on those sites.
-/
noncomputable section
namespace Noncomputability.Mask
open RealPauli Finset

variable {Ω : Type} (d : Ω → ℕ) {b m : ℕ} (e : Label d ≃+ Survival.Label b m)

def character : Label d →+ Dual d where
  toFun x :=
    { toFun := fun y => commForm e.toAddMonoidHom y x
      map_zero' := commForm_zero _ _
      map_add' := fun y z => commForm_add _ y z x }
  map_zero' := by
    ext y
    simp [commForm, cross, Survival.dot]
  map_add' x z := by
    apply AddMonoidHom.ext
    intro y
    have symm (a b) : commForm e.toAddMonoidHom a b = commForm e.toAddMonoidHom b a :=
      add_comm _ _
    exact (symm _ _).trans ((commForm_add _ x z y).trans (congrArg₂ (· + ·) (symm x y) (symm z y)))

variable [Fintype Ω]

def onSites (S : Finset Ω) : AddSubgroup (Label d) where
  carrier := {x | support d x ⊆ S}
  zero_mem' := by simp [support]
  add_mem' := by
    intro x y hx hy i hi
    by_contra h
    exact (mem_filter.mp hi).2 (show x i + y i = 0 by
      rw [show x i = 0 by by_contra hn; exact h (hx (mem_filter.mpr ⟨mem_univ i,hn⟩)),
          show y i = 0 by by_contra hn; exact h (hy (mem_filter.mpr ⟨mem_univ i,hn⟩)), zero_add])
  neg_mem' := by
    intro x hx
    change support d (-x) ⊆ S
    simpa [support] using (show support d x ⊆ S from hx)

def moves (S : Finset Ω) : AddSubgroup (Dual d) :=
  (onSites d S).map (character d e)

end Noncomputability.Mask

namespace Noncomputability.Control
open Graph Mask Finset
variable {b n : ℕ}

def payloadSites (n : ℕ) : Finset (Fin n × Site) :=
  univ.image (fun j => (j, .inr ()))

/-- The diagonal Paulis in the specified bases. A computational basis
uses a phase, while a Walsh basis uses a shift. -/
def phases (s : Fin 3 → Bool) (z : Fin n → Fin 3 → Graph.V b) :
    Mask.Label (portWidths (widths b) n)
  | (k, .inl (.inl j)) => if s j then (0,z k j) else (z k j,0)
  | (_, .inl (.inr _)) => 0
  | (_, .inr _) => 0

def phaseMoves (e : Mask.Label (portWidths (widths b) n) ≃+ Survival.Label (Graph.total b*n) 1)
    (s : Fin 3 → Bool) : AddSubgroup (Dual (portWidths (widths b) n)) :=
  let f : (Fin n → Fin 3 → Graph.V b) →+ Mask.Label (portWidths (widths b) n) :=
    { toFun := phases s
      map_zero' := by
        funext ⟨k, t⟩
        rcases t with ((j|i)|u)
        · cases h : s j <;> simp [phases,h] <;> rfl
        · rfl
        · rfl
      map_add' := by
        intro x y
        funext ⟨k,t⟩
        rcases t with ((j|i)|u)
        · cases h : s j <;> simp [phases,h] <;> rfl
        · simp [phases]
        · simp [phases] }
  ((character _ e).comp f).range

end Noncomputability.Control
end
end

/- Noncomputability.PayloadArrayModel -/
section
/-! # Arrays supported on the payload registers -/
noncomputable section
namespace Noncomputability.Control
open Graph Survival

def payloadArray (b n : ℕ) :
    Survival.Label b n →+ Mask.Label (Mask.portWidths (widths b) n) where
  toFun a
    | (_, .inl (.inl _)) => 0
    | (_, .inl (.inr _)) => 0
    | (k, .inr _) => (a.1 k, a.2 k)
  map_zero' := by
    funext ⟨_, t⟩
    rcases t with ((i|j)|u) <;> rfl
  map_add' x y := by
    funext ⟨_, t⟩
    rcases t with ((i|j)|u) <;> simp
    rfl

def payloadMap {b : ℕ} (L : Fin 5 → RandomPair.Change (V b)) (w : Fin 56 → RandomPair.Change (V b))
    (n : ℕ) : Survival.Label b n →+ Survival.Label (Graph.total b*n) 1 :=
  (Mask.flatEquiv (widths b) (physical L w) n).toAddMonoidHom.comp (payloadArray b n)

end Noncomputability.Control
end
end

/- Noncomputability.ArrayModel -/
section
/-! # The joint law of the second array and its restrictions

The Fourier coefficients are the expectations of the physical payload
shifts on the original input. All restrictions use the same joint law.
-/
noncomputable section
namespace Noncomputability.Layout.Ports
open Graph RealPauli Survival Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096

variable {b n : ℕ} (C : Ports b)

def moment (ρ : QIT.State (Rows (Graph.total b*n) 1)) (v : Rows b n) : ℂ :=
  (ρ.matrix * W (Control.payloadMap C.control C.helper n (v,0))).trace

def outcomes (ρ : QIT.State (Rows (Graph.total b*n) 1)) (y : Rows b n) : ℝ :=
  ((∑ v, sign (parity (v,y)) * C.moment ρ v) / (Fintype.card (Rows b n) : ℂ)).re

def restricted (ρ : QIT.State (Rows (Graph.total b*n) 1)) (S : Finset (Fin n))
    (y : Rows b S.card) : ℝ :=
  ∑ z : Rows b n, if (fun i => z (S.equivFin.symm i).val) = y then C.outcomes ρ z else 0

/-- The conditional entropy is averaged over the messages, then over
the independent switches. -/
def exposed {ι : Type} [Fintype ι] (p : ℝ) (E : QIT.Ensemble ι (Rows (Graph.total b*n) 1)) : ℝ :=
  ∑ S : Finset (Fin n), (∏ j, if j ∈ S then p else 1-p) *
    ((b : ℝ) * S.card - ∑ x, (E.probs x : ℝ) * Control.bits (C.restricted (E.states x) S))

end Noncomputability.Layout.Ports
end
end

/- Noncomputability.ReadoutDeficitModel -/
section
/-! # A subset of readouts with a common side register -/
noncomputable section
namespace Noncomputability.Switching
open Cyclic Finset

variable {n : ℕ}

/-- Put the retained symbols and the side register together, followed by
all omitted symbols. -/
def readoutCut (D B : Type) (S : Finset (Fin n)) :
    ((Fin n → D) × B) ≃ (Words D S × B) × Words D Sᶜ where
  toFun x := (((cut D S x.1).1, x.2), (cut D S x.1).2)
  invFun y := ((cut D S).symm (y.1.1,y.2), y.1.2)
  left_inv x := by simp
  right_inv y := by simp

variable {D B : Type} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]

/-- Keep the side register for every subset, including the empty one. -/
def readoutState (ρ : QIT.State ((Fin n → D) × B)) (S : Finset (Fin n)) :
    QIT.State (Words D S × B) :=
  (ρ.reindex (readoutCut D B S)).marginalA

/-- Total assigned width minus the conditional entropy of the selected
readouts in bits. -/
def readoutDeficit (width : Fin n → ℝ) (ρ : QIT.State ((Fin n → D) × B))
    (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ S, width i) - ((readoutState ρ S).vonNeumann - (readoutState ρ ∅).vonNeumann)

end Noncomputability.Switching
end
end

/- Noncomputability.ActivationModel -/
section
/-! # The finite readout estimates used in equations (5) through (7)

The data specify the preassigned choices, a joint state of the symbols
and the side register, and the second input ensemble for each subtuple.
The physical realization must verify the four conditions below.
-/
noncomputable section
namespace Noncomputability.Layout
open Graph Switching Finset RealPauli
open scoped Classical
set_option synthInstance.maxSize 8192

structure Readouts (b n : ℕ) (T D B ι : Type) [Fintype T]
    [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype ι] where
  q : T → ℝ
  nonneg : ∀ t, 0 ≤ q t
  one : ∑ t, q t = 1
  width : T → Fin n → ℝ
  state : T → QIT.State ((Fin n → D) × B)
  input : T → Finset (Fin n) → QIT.Ensemble ι (Survival.Rows (total b*n) 1)

namespace Readouts
variable {b n : ℕ} {T D B ι : Type} [Fintype T]
    [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype ι]
    (r : Readouts b n T D B ι)

def bits (t : T) (S : Finset (Fin n)) := ∑ i ∈ S, r.width t i

def labelEntropy (t : T) (S : Finset (Fin n)) : ℝ :=
  -(∑ x, QIT.xlog2 ((r.input t S).probs x : ℝ))

def loss (t : T) (S : Finset (Fin n)) := readoutDeficit (r.width t) (r.state t) S

def info (C : Ports b) (t : T) (S : Finset (Fin n)) : ℝ :=
  let E := r.input t S
  C.meanOutput n E.averageState - ∑ x, (E.probs x : ℝ) * C.meanOutput n (E.states x)

def joined (C : Ports b) (p : ℝ)
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (t : T) (S : Finset (Fin n)) : ℝ :=
  let E := r.input t S
  ((total b*n : ℕ) : ℝ) - ∑ x, (E.probs x : ℝ) *
    Mask.joinedEntropy (widths b) n p C.R A (E.states x)

def mean {p : ℝ} (w : Law n p) (f : T → Finset (Fin n) → ℝ) : ℝ :=
  ∑ t, r.q t * ∑ S, w.mass S * f t S

/-- The label has the assigned width up to the marginal deficit.
The last inequality bounds the extra information in the first output
when the second one is already available. -/
structure Conditions (C : Ports b) (Δ slack : ℝ) : Prop where
  marginal : ∀ t S, ((total b*n : ℕ) : ℝ) - (r.input t S).averageState.vonNeumann ≤ Δ
  size : ∀ t S, r.labelEntropy t S ≤ r.bits t S
  uniform : ∀ t S, r.bits t S - r.labelEntropy t S ≤ Δ
  extra : ∀ t S, r.loss t S - (r.bits t S - r.labelEntropy t S) ≤ r.info C t S + slack

end Readouts
end Noncomputability.Layout
end
end

/- Noncomputability.ReadoutBoundsModel -/
section
/-! # A finite version of the readout implication with explicit constants -/
noncomputable section
namespace Noncomputability.Layout.Ports
open Nonadditivity Channels FlagEntropy Graph Switching RealPauli Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

/-- The first displacement representation describes the paired profile.
The second realizes the product of the same channel branches and describes
the intersection of the three variants. Both are chosen before the input.
The conclusion is conditional on the readout inequalities in Conditions. -/
def ReadoutEstimate {b : ℕ} (C : Ports b) (p : ℝ) : Prop :=
  ∀ n : ℕ, let d := Mask.portWidths (widths b) n
           let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
    ∃ A J : Mask.Dual d → unitary (Register (total b*n) 1),
      Mask.ActsBySigns d e A ∧ Mask.ActsBySigns d e J ∧
      Mask.BlockAction C.switched C.T (widths b) n id
        (fun u => ∏ j, Mask.switchWeight (widths b) p (u j))
        (fun u => Mask.erase d (Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u))) A ∧
      (∀ f, (J (Mask.portSum (widths b) n f)).val = Mask.portMatrix (widths b) n C.U f) ∧
      ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
        (up : Law n (3/5)) (w : Law n p)
        (T D B ι : Type) [Fintype T] [Fintype D] [DecidableEq D] [Fintype B]
        [DecidableEq B] [Fintype ι] [DecidableEq ι] (r : Readouts b n T D B ι),
        let ρ := toState (pureState v hv)
        let Δ := ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann
        let H := Mask.productExcess (widths b) n p C.R A ρ
        let K := p*Δ + 180*(1-p)*n
        let f := Mask.switchProfile (widths b) n p C.R A ρ
        let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Site))
        let M := p * (∑ t, r.q t * ∑ i, r.width t i)
        let g := V + p*M - r.mean w r.loss
        let Ξ := g + 246*n
        r.Conditions C Δ (4*(H+K)) →
          8*(n : ℝ) ≤ Ξ ∧ H+345*n ≤ 5*Ξ ∧ 9*Δ ≤ 50*17090328*Ξ ∧
          p*M - (6*17090328+21)*Ξ ≤ r.mean w (r.info C) ∧
          p*M - (18*17090328+109)*Ξ ≤ r.mean w (r.joined C p J)

end Noncomputability.Layout.Ports
end
end

/- Noncomputability.ArrayBoundsModel -/
section
/-! # The exposed array bound under the first readout estimates -/
noncomputable section
namespace Noncomputability.Layout.Ports
open Nonadditivity Channels FlagEntropy Graph Switching RealPauli Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

/-- Average the deficit of the actual exposed symbols over the
preassigned readouts and their activations. The independent switches
on the second input have already been averaged in `exposed`. -/
def ArrayEstimate {b : ℕ} (C : Ports b) (p : ℝ) : Prop :=
  ∀ n : ℕ, let d := Mask.portWidths (widths b) n
           let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
    ∃ A J : Mask.Dual d → unitary (Register (total b*n) 1),
      Mask.ActsBySigns d e A ∧ Mask.ActsBySigns d e J ∧
      Mask.BlockAction C.switched C.T (widths b) n id
        (fun u => ∏ j, Mask.switchWeight (widths b) p (u j))
        (fun u => Mask.erase d (Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u))) A ∧
      (∀ f, (J (Mask.portSum (widths b) n f)).val = Mask.portMatrix (widths b) n C.U f) ∧
      ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
        (up : Law n (3/5)) (w : Law n p)
        (T D B ι : Type) [Fintype T] [Fintype D] [DecidableEq D] [Fintype B]
        [DecidableEq B] [Fintype ι] [DecidableEq ι] (r : Readouts b n T D B ι),
        let ρ := toState (pureState v hv)
        let Δ := ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann
        let H := Mask.productExcess (widths b) n p C.R A ρ
        let K := p*Δ + 180*(1-p)*n
        let f := Mask.switchProfile (widths b) n p C.R A ρ
        let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Site))
        let M := p * (∑ t, r.q t * ∑ i, r.width t i)
        let g := V + p*M - r.mean w r.loss
        let Ξ := g + 246*n
        r.Conditions C Δ (4*(H+K)) →
          8*(n : ℝ) ≤ Ξ ∧ H+345*n ≤ 5*Ξ ∧ 9*Δ ≤ 50*17090328*Ξ ∧
          p*M - (6*17090328+21)*Ξ ≤ r.mean w (r.info C) ∧
          p*M - (18*17090328+109)*Ξ ≤ r.mean w (r.joined C p J) ∧
          p*M - (18*17090328+132)*Ξ ≤ r.mean w (fun t S => C.exposed p (r.input t S))

end Noncomputability.Layout.Ports
end
end

/- Noncomputability.ReducedModel -/
section
/-! # Bipartite state obtained by discarding a finite register -/

noncomputable section
namespace Noncomputability.Control
open scoped Matrix ComplexOrder

variable {D T I J : Type} [Fintype D] [Fintype T] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- Outcome probabilities after summing over the discarded register. -/
def weight (x : D → T → ℂ) (t : T) : ℝ := ∑ d, Complex.normSq (x d t)

/-- Split the retained register according to `s`, then take the Gram matrix
of the amplitudes along the discarded register. -/
def reduced (x : D → T → ℂ) (unit : ∑ t, weight x t = 1) (s : T ≃ I × J) :
    QIT.State (I × J) :=
  let M : Matrix (I × J) D ℂ := fun z d => x d (s.symm z)
  { matrix := M * Mᴴ
    pos := Matrix.posSemidef_self_mul_conjTranspose M
    trace_eq_one := by
      have h : ∑ z, weight x (s.symm z) = 1 := (s.symm.sum_comp (weight x)).trans unit
      calc
        _ = ((∑ z, weight x (s.symm z) : ℝ) : ℂ) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
          simp [M, Complex.mul_conj, weight]
        _ = 1 := by rw [h, Complex.ofReal_one] }

end Noncomputability.Control
end
end

/- Noncomputability.CutBoundModel -/
section
/-! # Correlations across a specified tensor decomposition -/
namespace Noncomputability.Control

/-- The bound is on the retained state after tracing out D.
The witness supplies normalization of the original vector. -/
def CutBound {D T I J : Type} [Fintype D] [Fintype T] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (x : D → T → ℂ) (s : T ≃ I × J) (δ : ℝ) : Prop :=
  ∃ unit : ∑ t, weight x t = 1, QIT.mutualInformation (reduced x unit s) ≤ δ

end Noncomputability.Control
end

/- Noncomputability.SmoothingModel -/
section
/-! # Smoothed purity at a fixed length

The flag is classical. The original and nearby pure vectors are shared
by all branches. Entropy rates and exponents here are in nats.
-/
namespace Noncomputability.Smoothing
open Nonadditivity Entropy Channels

def Witness (n : ℕ) (h a ε : ℝ) : Prop :=
  ∃ (I O K F : Type) (_fi : Fintype I) (_di : DecidableEq I)
    (_fo : Fintype O) (_do : DecidableEq O) (_fk : Fintype K) (_ff : Fintype F)
    (N : F → KrausChannel I O K) (p : F → ℝ) (u v : I → ℂ)
    (hu : ∑ i, Complex.normSq (u i) = 1) (hv : ∑ i, Complex.normSq (v i) = 1),
    (∀ f, 0 ≤ p f) ∧ (∑ f, p f = 1) ∧
    (∑ f, p f * ((N f).output (pureState u hu)).vonNeumann) ≤ n*h ∧
    (∑ i, Complex.normSq (u i - v i)) ≤ ε^2 ∧
    (∑ f, p f * ((N f).output (pureState v hv)).purity) ≤ Real.exp (-(n : ℝ)*(a-ε))

end Noncomputability.Smoothing
end

/- Noncomputability.MaskBranchModel -/
section
/-!
# The action of an ordinary mask on matrix units

The left register I is retained and J is traced out. Testing the B output
with a Pauli must give exactly the corresponding input coefficient or zero,
as prescribed by the public flag. This specification is linear in the input.
-/
noncomputable section
namespace Noncomputability.Mask
open Nonadditivity.Channels Sharing

variable {I J B K : Type} [Fintype I] [Fintype J] [Fintype B] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq B]

def response (N : KrausChannel ((I × J) × B) (I × B) K) (P : Matrix B B ℂ)
    (x y : (I × J) × B) (i k : I) : ℂ :=
  ∑ a, ∑ u, ∑ v, N.kraus a (i,u) x * star (N.kraus a (k,v) y) * P v u

def target (P : Matrix B B ℂ) (x y : (I × J) × B) (i k : I) : ℂ :=
  if x.1.1 = i ∧ y.1.1 = k ∧ x.1.2 = y.1.2 then P y.2 x.2 else 0

def Implements {Ω : Type} [Fintype Ω] (d : Ω → ℕ) {b : ℕ} (e : Label d ≃+ Survival.Label b 1)
    (N : Flag d → KrausChannel ((I × J) × Word b) (I × Word b) K) : Prop :=
  ∀ g z x y i k, response (N g) (singleW d e z) x y i k =
    if keep d g z then target (singleW d e z) x y i k else 0

end Noncomputability.Mask
end
end

/- Noncomputability.MeanCutModel -/
section
/-! # Conditional entropy of a mask for a specified tensor decomposition -/

namespace Noncomputability.Control
open Nonadditivity Channels Entropy FlagEntropy Sharing

/-- The output retains I and the masked word and discards J. The bound on
the conditional entropy in bits is averaged over the public mask flag. -/
def MeanCut {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ) {b : ℕ}
    (e : Mask.Label d ≃+ Survival.Label b 1)
    {T I J : Type} [Fintype T] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (x : Word b → T → ℂ) (s : T ≃ I × J) (Γ : ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K)
    (A : Mask.Flag d → KrausChannel ((I × J) × Word b) (I × Word b) K)
    (_ : Mask.Implements d e A)
    (hu : ∑ z : (I × J) × Word b, Complex.normSq (x z.2 (s.symm z.1)) = 1),
    let u := pureState (fun z : (I × J) × Word b => x z.2 (s.symm z.1)) hu
    (∑ g, Mask.weight d g * (toState ((A g).output u)).conditionalEntropy) ≤ Γ

end Noncomputability.Control
end

/- Noncomputability.MaskedViewModel -/
section
/-! # The unmasked marginal in one-row coordinates -/

noncomputable section
namespace Noncomputability.Control
open Nonadditivity Entropy FlagEntropy Sharing Survival

/-- Identify a single row of a binary register with its word. -/
def rowWord (b : ℕ) : Rows b 1 ≃ Word b where
  toFun x := x 0
  invFun v _ := v
  left_inv x := funext fun i => congrArg x (Subsingleton.elim 0 i)
  right_inv _ := rfl

/-- Move J to the last position and trace it out. The other two registers
are retained, including their correlations. -/
def beforeMask {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {b : ℕ} (u : DensityMatrix ((I × J) × Word b)) : QIT.State (I × Rows b 1) :=
  let h := rowWord b
  let e : ((I × J) × Word b) ≃ ((I × Rows b 1) × J) :=
    { toFun z := ((z.1.1,h.symm z.2),z.1.2)
      invFun z := ((z.1.1,z.2),h z.1.2)
      left_inv z := by simp
      right_inv z := by simp }
  ((toState u).reindex e).marginalA

end Noncomputability.Control
end
end


