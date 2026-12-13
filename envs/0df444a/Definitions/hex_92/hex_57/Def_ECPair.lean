-- Prove2me | Definitions.hex_92.hex_57.Def_ECPair
-- name    : ECPair
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:47:42.919141+00:00
-- url     : https://prove2.me/theorems/9257185f-3dfb-587c-8637-8003517b9b97
-- title:
--   Explicit channel projections and the integer Bell-pair offset
-- statement:
--   The ordered Weyl register fixes two channel projections. The mask weight and the signed offset are specified by integer arithmetic in the prime and the total width. A common Bell basis controls the Schmidt rank of each vector in the joint decomposition.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include CapacityGap.Bell, EntanglementCost.FixedSizes, EntanglementCost.FixedRank, EntanglementCost.Passing, EntanglementCost.JointPreparation. Channel lemmas adapted from J. Wang, Non-additivity-of-Classical-Capacities (54be0dc) and Holevo-Additivity-Gap (635aa93).

import Definitions.hex_7c.hex_91.Def_ECRegister
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/- CapacityGap.Bell -/
section
namespace Nonadditivity.Bell

open Finset

/-- Shannon entropy in nats of a mass function on a finite alphabet. -/
noncomputable def entropy {G : Type*} [Fintype G] (q : G → ℝ) : ℝ :=
  -∑ y, q y * Real.log (q y)
theorem entropy_uniform {G : Type*} [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : S.Nonempty) : entropy (uniformOn S) = Real.log S.card := by
  classical
  have hn : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  unfold entropy uniformOn
  simp only [apply_ite Real.log, ite_mul, mul_ite, mul_zero, zero_mul,
    Real.log_inv, Real.log_zero]
  simp [hn]
end Nonadditivity.Bell
end

/- EntanglementCost.FixedSizes -/
section
/-! Entropy of the public flags, rank budget, and size of both environments. -/
noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity Channels Entropy ActualConsequences
open SubsetCapacity (prob pairChannel prob_sum)
open scoped Matrix Classical
variable {p m h w : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ

theorem mask_entropy (hw : w ≤ m) :
    shannon (law (m:=m) w) = Real.log (layer m w).card := by
  have he : law (m:=m) w = Bell.uniformOn (layer m w) := by
    funext b
    simp [law,Bell.uniformOn,layer]
  rw [he]
  exact Bell.entropy_uniform _ (Finset.card_pos.mp (layer_pos hw))

theorem pair_mixed {A R : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype R] [DecidableEq R] [Nonempty R] (V : A → R → unitary (Matrix d d ℂ)) :
    ((pairChannel V).output (maximallyMixed d)).vonNeumann =
      Real.log (Fintype.card A) + Real.log (Fintype.card d) := by
  have qp (x) : 0 ≤ prob A x := by unfold prob; positivity
  have he : pairChannel V = Reported.channel (prob A) qp (prob_sum A) V := by
    have hm : prob (A × R) = Reported.mass (prob A) := by
      funext x
      simp [prob,Reported.mass,Fintype.card_prod,mul_comm]
    unfold pairChannel Reported.channel
    congr 1
  have hu : shannon (prob A) = Real.log (Fintype.card A) := by
    have eq : prob A = Bell.uniformOn Finset.univ := by ext; simp [Bell.uniformOn,prob]
    rw [eq,← Finset.card_univ]
    exact Bell.entropy_uniform _ Finset.univ_nonempty
  rw [he,Reported.mixed,hu]

theorem partner_mixed (hh : 0 < h) (U : G → unitary (Matrix d d ℂ)) :
    ((Dilation.partner hh U).output (maximallyMixed d)).vonNeumann =
      Real.log (Fintype.card F) + Real.log (Fintype.card d) := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  exact pair_mixed (fun (A : F) (r : Fin m → Fin h) =>
    BellOutput.conjugateUnitary (U (Dilation.word A r)))

theorem bound_pos (hh : 0 < h) (hw : w ≤ m) :
    0 < rankBound p m h w := by
  have hl := layer_pos hw
  have hp := (Fact.out : p.Prime).pos
  unfold rankBound
  positivity

theorem rank_entropy (hh : 0 < h) (hw : w ≤ m) (U : G → unitary (Matrix d d ℂ))
    (hc : Fintype.card d * Fintype.card d = p^m) :
    ((fixed hw U).output (maximallyMixed d)).vonNeumann +
      ((Dilation.partner hh U).output (maximallyMixed d)).vonNeumann -
      Real.log (rankBound p m h w) = w * Real.log ((p:ℝ)/h) := by
  have hp := (Fact.out : p.Prime).pos
  have hl := layer_pos hw
  have hd : Real.log (Fintype.card d) + Real.log (Fintype.card d) = m * Real.log p := by
    rw [← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul,hc,Nat.cast_pow,Real.log_pow]
  rw [fixed_mixed,mask_entropy hw,partner_mixed,rankBound]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,Real.log_pow, Nat.cast_sub hw,
    Real.log_div (by positivity) (by positivity)]
  linarith only [hd]

theorem dimensions (hh : 0 < h) (hw : w ≤ m) (U : G → unitary (Matrix d d ℂ))
    (hc : Fintype.card d * Fintype.card d = p^m) :
    (channelState (.ofKraus (fixed hw U))).dim *
      (channelState (.ofKraus (Dilation.partner hh U))).dim = ((2*p*(p-1))^2*h)^m := by
  change Fintype.card ((M × d) × (M × G)) *
    Fintype.card ((F × d) × (F × (Fin m → Fin h))) = _
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,ZMod.card,ZMod.card_units]
  rw [mul_pow,← pow_mul, Nat.mul_comm 2 m,pow_mul]
  simp only [mul_pow, pow_two, ← hc]
  ac_rfl

end EntanglementCost.Masks
end
end

/- EntanglementCost.FixedRank -/
section
/-! A single orthonormal Bell basis witnesses the claimed Schmidt-number bound. -/
noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity Dilation BellColumns Channels Entropy CoreTensor
open scoped Classical Matrix
variable {p m h w : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ

theorem fixed_rank (U : G → unitary (Matrix d d ℂ)) (W : G → Matrix d d ℂ)
    (hW : ∀ y, W y = (U y : Matrix d d ℂ)) (phase : G → G → ℂ)
    (mul : ∀ y z, W y * W z = phase y z • W (y + z))
    (unit : ∀ y z, Complex.normSq (phase y z) = 1) (adj : ∀ y, (W y)ᴴ = W (-y))
    (orth : ∀ a b, ((W a)ᴴ * W b).trace = if a = b then (Fintype.card d : ℂ) else 0)
    (e : (d × d) ≃ G) (hh : 0 < h) (hhp : h ≤ p) (hw : w ≤ m) (a : G) :
    (((fixed hw U).tensor (partner hh U)).output (input W orth a)).matrix.rank ≤
      rankBound p m h w := by
  have hr := fixed_bell_output U W hW phase mul unit adj orth e hh hhp hw a
  have hb : ((fixedReadout hw hh U e).output (input W orth a)).matrix.rank ≤
      rankBound p m h w := by
    rw [hr]
    apply (Matrix.rank_mul_le_left _ _).trans
    apply (Matrix.rank_mul_le_right _ _).trans
    rw [Matrix.rank_diagonal]
    exact label_count hhp w a
  have eq {I O K O' : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
      [Fintype K] [Fintype O'] [DecidableEq O'] (T : KrausChannel I O K)
      (E : O ≃ O') (ρ : DensityMatrix I) :
      ((T.reindex (Equiv.refl _) E).output ρ).matrix.rank = (T.output ρ).matrix.rank := by
    have hm : ((T.reindex (Equiv.refl _) E).output ρ).matrix =
        Matrix.reindex E E (T.output ρ).matrix := KrausChannel.reindex_map T (Equiv.refl _) E _
    rw [hm,Matrix.rank_reindex]
  rw [fixedReadout,eq,eq] at hb
  exact hb

theorem basis_rank (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (two : (2 : ZMod p) ≠ 0)
    (X : Representation B d) (hd : Fintype.card G = Fintype.card d * Fintype.card d)
    (hh : 0 < h) (hhp : h ≤ p) (hw : w ≤ m) :
    let U := (SprinklingChart.system B ha hn two X hd).U
    ∃ V : unitary (Matrix (d × d) (d × d) ℂ), ∀ j,
      (((fixed hw U).tensor (partner hh U)).output (column V j)).matrix.rank ≤
        rankBound p m h w := by
  let S := SprinklingChart.system B ha hn two X hd
  let W := fun y => (S.U y : Matrix d d ℂ)
  choose phase phase_unit mul using S.mul
  have adj (a : G) : (W a)ᴴ = W (-a) := by
    change (X.W (-DualMask.dual B hn a))ᴴ = X.W (-DualMask.dual B hn (-a))
    rw [← X.adjoint, map_neg]
  let e : (d × d) ≃ G := Fintype.equivOfCardEq ((Fintype.card_prod d d).trans hd.symm)
  have orth : ∀ a b, ((W a)ᴴ * W b).trace = if a = b then (Fintype.card d : ℂ) else 0 :=
    displacement_orthogonal B ha hn X
  have he := BellReadout.bell_columns_unitary (W ∘ e) (by
    intro a b
    simp only [Function.comp_apply,orth,e.injective.eq_iff])
  refine ⟨⟨_,he⟩,fun j => ?_⟩
  exact fixed_rank S.U W (fun _ => rfl) phase mul phase_unit adj orth e hh hhp hw (e j)

theorem column_bound (B : LinearMap.BilinForm (ZMod p) (Fin m → ZMod p))
    (ha : B.IsAlt) (hn : B.Nondegenerate) (two : (2 : ZMod p) ≠ 0)
    (X : Representation B d)
    (hd : Fintype.card (Fin m → ZMod p) = Fintype.card d * Fintype.card d)
    (hh : 0 < h) (hhp : h ≤ p) (hw : w ≤ m) :
    let U := (SprinklingChart.system B ha hn two X hd).U
    ∃ (hnn : ∀ b : Mask m, 0 ≤ law w b) (hs : ∑ b : Mask m, law w b = 1),
    let P := Reported.channel (law w) hnn hs (fun b y => U (MaskAction.erase b y))
    ∃ V : unitary (Matrix (d × d) (d × d) ℂ), ∀ j,
      ((P.tensor (partner hh U)).output (column V j)).matrix.rank ≤
        (layer m w).card * Fintype.card (Fin m → (ZMod p)ˣ) * (h^w * p^(m-w)) := by
  intro U
  exact ⟨nonneg _, total hw, basis_rank B ha hn two X hd hh hhp hw⟩

end EntanglementCost.Masks
end
end

/- EntanglementCost.Passing -/
section
noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity DeterministicCatalogue DeterministicFrequency Finset
open scoped Classical
variable {p H : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem retention (q : QualitativeParameters.Bounds p) : q.l ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith only [q.retention_lo], by linarith only [q.retention_hi]⟩
end EntanglementCost.Masks
end
end

/- EntanglementCost.JointPreparation -/
section
noncomputable section
namespace EntanglementCost
open Nonadditivity Channels ActualConsequences DeterministicCatalogue DeterministicFrequency
open Entropy
open scoped Classical

namespace Masks
variable {p w : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem protected_size (m : ℕ) (q : QualitativeParameters.Bounds p) :
    let w := ⌈(m:ℝ)*q.l⌉₊
    w ≤ m ∧ m*q.l ≤ w ∧ |(w:ℝ)-m*q.l| ≤ 1 := by
  intro w
  have ht := retention q
  have h : (m:ℝ)*q.l ≤ w := Nat.le_ceil _
  refine ⟨Nat.ceil_le.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) ht.2), h, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith only [Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ht.1)]
def stateOf {I A B : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : KrausChannel I A B) : PairState := ⟨A,B,projection P⟩

theorem stateOf_flat {I A B : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [db : DecidableEq B]
    (P : KrausChannel I A B) : IsFlat (stateOf P).state (Fintype.card I) := by
  have he : db = (channelState (.ofKraus P)).db := Subsingleton.elim _ _
  cases he
  exact channelState_flat (.ofKraus P)

end Masks
end EntanglementCost
end
end

/- EntanglementCost.Offset -/
section
/-!
# An integer Bell-pair offset from p and m alone

All operations in this file are executable on natural numbers or integers.
The formulas concern computability. Their values can be extremely large.
-/
namespace EntanglementCost.Offset

def weight (p m : ℕ) :=
  let k := Nat.sqrt p
  (m*(p-k)) ⌈/⌉ (p+k^2-2*k)

def jointRank (p m : ℕ) :=
  let w := weight p m
  m.choose w * (p-1)^m * ((Nat.sqrt p)^w * p^(m-w))

def denominator (p : ℕ) := (Nat.sqrt p)^2 * (p-1)
def numerator (p : ℕ) := denominator p + (p-Nat.sqrt p)^2

def upper (p m : ℕ) := jointRank p m * (numerator p)^m
def lower (p m : ℕ) := ((p-1)^2 * p * denominator p)^m

/-- Positive means that the second branch receives the Bell pairs. -/
def pairs (p m : ℕ) : ℤ :=
  (Nat.log 2 (upper p m) : ℤ) - Nat.log 2 (lower p m) + ((4*m)/p : ℕ)

end EntanglementCost.Offset
end

/- EntanglementCost.OffsetRounding -/
section
/-! Recover the mask and joint rank with integers and bound the error of integer logarithms. -/
noncomputable section
namespace EntanglementCost.Offset
open Nonadditivity Masks Finset
variable {p m : ℕ} [Fact p.Prime]

theorem weight_eq (q : QualitativeParameters.Bounds p) (m : ℕ) :
    weight p m = ⌈(m:ℝ)*q.l⌉₊ := by
  let k := Nat.sqrt p
  have hk : k < p := Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt
  have h : 2*k < p+k^2 := by nlinarith only [hk,Nat.le_mul_self k]
  have hd : 0 < p+k^2-2*k := by omega
  have hl : (m:ℝ)*q.l = ((m*(p-k):ℕ):ℝ) / ((p+k^2-2*k:ℕ):ℝ) := by
    rw [q.l_eq,q.root_eq,Nat.cast_sub h.le,Nat.cast_mul,Nat.cast_sub hk.le]
    push_cast
    rw [mul_div_assoc]
  rw [hl]
  apply eq_of_forall_ge_iff
  intro n
  unfold weight
  dsimp only
  rw [ceilDiv_le_iff_le_mul hd,Nat.ceil_le,div_le_iff₀ (by exact_mod_cast hd : 0 < ((p+k^2-2*k:ℕ):ℝ))]
  rw [mul_comm (n:ℝ),← Nat.cast_mul,Nat.cast_le]

theorem layer_card (m w : ℕ) : (layer m w).card = m.choose w := by
  have eq : (layer m w).card = ((univ : Finset (Fin m)).powersetCard w).card := by
    apply card_bij (fun b _ => sites b)
    · intro b hb
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hb).2⟩
    · intro b _ c _ he
      funext i
      have h : i ∈ sites b ↔ i ∈ sites c := by rw [he]
      simpa [sites] using h
    · intro s hs
      let b := fun i => decide (i ∈ s)
      have hb : sites b = s := by ext; simp [sites,b]
      exact ⟨b, mem_filter.mpr ⟨mem_univ _,hb ▸ (mem_powersetCard.mp hs).2⟩,hb⟩
  rw [eq,card_powersetCard,card_univ,Fintype.card_fin]

theorem jointRank_eq (q : QualitativeParameters.Bounds p) (m : ℕ) :
    jointRank p m = rankBound p m (Nat.sqrt p) ⌈(m:ℝ)*q.l⌉₊ := by
  simp only [jointRank,rankBound,weight_eq q,layer_card,Fintype.card_fun,
    Fintype.card_fin,ZMod.card_units]

private theorem integer_log (n : ℕ) :
    (Nat.log 2 n:ℝ) ≤ Scalar.log2 n ∧ Scalar.log2 n < (Nat.log 2 n:ℝ)+1 := by
  have he : Nat.log 2 n = ⌊Scalar.log2 n⌋₊ := by
    simpa [Scalar.log2,Real.logb] using (Real.natFloor_logb_natCast 2 n).symm
  rw [he]
  exact ⟨Nat.floor_le (div_nonneg (Real.log_natCast_nonneg _) (Real.log_pos one_lt_two).le),
    Nat.lt_floor_add_one _⟩

omit [Fact p.Prime] in
theorem offset_error (p m : ℕ) :
    |(pairs p m:ℝ) - (Scalar.log2 (upper p m) - Scalar.log2 (lower p m) + 4*m/p)| ≤ 2 := by
  have floor : ⌊4*(m:ℝ)/p⌋₊ = 4*m/p := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using (Nat.floor_div_eq_div (K:=ℝ) (4*m) p)
  have bounds := And.intro (Nat.floor_le (by positivity : 0 ≤ 4*(m:ℝ)/p))
    (Nat.lt_floor_add_one (4*(m:ℝ)/p))
  rw [floor] at bounds
  unfold pairs
  simp only [Int.cast_add,Int.cast_sub,Int.cast_natCast]
  rw [abs_le]
  constructor <;> linarith only [bounds,integer_log (upper p m),integer_log (lower p m)]

end EntanglementCost.Offset
end
end

/- EntanglementCost.Catalogue.Pair -/
section
/-! The pair in Theorem 2. The mask weight is obtained by integer
division. The order and width of the blocks depend only on p and H. -/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity Channels DeterministicCatalogue Masks
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

theorem weight_le (p m : ℕ) [Fact p.Prime] : Offset.weight p m ≤ m := by
  let k := Nat.sqrt p
  have hk : k < p := Nat.sqrt_lt_self (Fact.out : p.Prime).one_lt
  have h : 2*k < p+k^2 := by nlinarith only [hk,Nat.le_mul_self k]
  have hd : 0 < p+k^2-2*k := by omega
  unfold Offset.weight
  dsimp only
  rw [ceilDiv_le_iff_le_mul hd,mul_comm _ m]
  apply Nat.mul_le_mul_left
  have h2 : k ≤ k^2 := by simpa [sq] using Nat.le_mul_self k
  change p-k ≤ p+k^2-2*k
  omega

variable (R : Register p)

def first := fixed (weight_le p R.width) R.S.U
def second := Dilation.partner (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) R.S.U

def projections (two : (2 : ZMod p) ≠ 0) (H : ℕ) : PairState × PairState :=
  let R := assemble two (orderedBlocks p H)
  (stateOf (first R),stateOf (second R))

theorem card_sq : Fintype.card R.D * Fintype.card R.D = p^R.width := by
  have k := R.S.card
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_two] at k
  exact k.symm

theorem card_dim (H : ℕ) (width : R.width = 2*H) : Fintype.card R.D = p^H := by
  have k := card_sq R
  rw [← sq,width,mul_comm 2,pow_mul] at k
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) k

theorem columns (w : ℕ) (hw : w ≤ R.width) :
    ∃ V : unitary (Matrix (R.D × R.D) (R.D × R.D) ℂ), ∀ j,
      (((fixed hw R.S.U).tensor (second R)).output (column V j)).matrix.rank ≤
        rankBound p R.width (Nat.sqrt p) w := by
  let W := fun y => (R.S.U y : Matrix R.D R.D ℂ)
  choose phase phase_unit mul using R.S.mul
  let e : (R.D × R.D) ≃ (Fin R.width → ZMod p) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,R.S.card,pow_two])
  have he := BellReadout.bell_columns_unitary (W ∘ e) (by
    intro a b
    simp only [Function.comp_apply,W,R.orth,e.injective.eq_iff])
  refine ⟨⟨_,he⟩,fun j => ?_⟩
  exact fixed_rank R.S.U W (fun _ => rfl) phase mul phase_unit R.adj R.orth e
    (Nat.sqrt_pos.mpr (Fact.out : p.Prime).pos) (Nat.sqrt_le_self p) hw (e j)

end EntanglementCost.Catalogue
end
end


