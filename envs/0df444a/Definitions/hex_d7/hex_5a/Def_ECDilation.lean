-- Prove2me | Definitions.hex_d7.hex_5a.Def_ECDilation
-- name    : ECDilation
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:40:32.313275+00:00
-- url     : https://prove2.me/theorems/d75abe4e-62fb-52c6-8454-f76105fc452e
-- title:
--   Capacity of the multiplier channel
-- statement:
--   A random nonzero field multiplier is reported while the interval index remains hidden. Fourier attenuation bounds the average purity of the conditional outputs. An entropy estimate and a permutation of the Kraus indices extend the analysis to an arbitrary number of channel uses.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include CapacityGap.ListMoment, Nonadditivity.ConjugateChannel, CapacityGap.SubsetCapacity, CapacityGap.Dilation, CapacityGap.DilationMoment. Channel lemmas adapted from J. Wang, Non-additivity-of-Classical-Capacities (54be0dc) and Holevo-Additivity-Gap (635aa93).

import Definitions.hex_44.hex_16.Def_ECWeyl
import Definitions.hex_d4.hex_10.Def_DVContact
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/- CapacityGap.ListMoment -/
section
noncomputable section

open scoped BigOperators ComplexConjugate Matrix
open Finset

namespace Nonadditivity.ListMoment
/-- Conditional normalized Fourier amplitude of the list at one site. -/
def coefficient {p : ℕ} [NeZero p] (h : ℕ) (H : Finset (ZMod p)) (a : ZMod p) : ℂ :=
  (∑ y ∈ H, ZMod.stdAddChar (a*y)) / (h : ℂ)

end Nonadditivity.ListMoment
end
end

/- Nonadditivity.ConjugateChannel -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/


/-!
# Conjugate channels and minimum output entropy

The conjugate input operation is a proved involution on actual density
matrices. Conjugate channels have identical output entropy ranges, so their
minimum output entropies agree. No entropy-preservation condition is assumed.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped Matrix ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a Hermitian state, transpose equals entrywise conjugation. -/
theorem DensityMatrix.conjugate_matrix_eq_map_star (ρ : DensityMatrix ι) :
    ρ.conjugate.matrix = ρ.matrix.map star := by
  ext i j
  have h := congrArg (fun M : Matrix ι ι ℂ => M j i) ρ.positive.isHermitian.eq
  simpa [DensityMatrix.conjugate, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.star_apply] using h.symm

@[simp] theorem DensityMatrix.conjugate_conjugate (ρ : DensityMatrix ι) :
    ρ.conjugate.conjugate = ρ := by
  apply DensityMatrix.ext
  simp [DensityMatrix.conjugate]

end Nonadditivity.Entropy

namespace Nonadditivity.Channels.KrausChannel

open scoped Matrix ComplexOrder
open Nonadditivity.Entropy

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
variable [Fintype ο] [DecidableEq ο] [Fintype κ]

/-- The concrete conjugate-channel map acts on actual conjugate states. -/
@[simp] theorem conjugate_output (T : KrausChannel ι ο κ) (ρ : DensityMatrix ι) :
    T.conjugate.output ρ.conjugate = (T.output ρ).conjugate := by
  apply DensityMatrix.ext
  rw [output_matrix, ρ.conjugate_matrix_eq_map_star, conjugate_map,
    (T.output ρ).conjugate_matrix_eq_map_star, output_matrix]

/-- The conjugate channel and original channel have equal entropy on
corresponding conjugate inputs. -/
@[simp] theorem conjugate_output_entropy (T : KrausChannel ι ο κ)
    (ρ : DensityMatrix ι) :
    (T.conjugate.output ρ.conjugate).vonNeumann = (T.output ρ).vonNeumann := by
  rw [conjugate_output, DensityMatrix.conjugate_entropy]

/-- Every input of the conjugate channel corresponds to a conjugate input
of the original channel; conjugation is surjective rather than an assumption. -/
theorem conjugate_output_entropy_all (T : KrausChannel ι ο κ)
    (ρ : DensityMatrix ι) :
    (T.conjugate.output ρ).vonNeumann = (T.output ρ.conjugate).vonNeumann := by
  simpa only [DensityMatrix.conjugate_conjugate] using
    conjugate_output_entropy T ρ.conjugate
end Nonadditivity.Channels.KrausChannel
end
end

/- CapacityGap.SubsetCapacity -/
section
/-! The physical flagged list channel and its all-blocklength converse. -/
noncomputable section
namespace Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]
abbrev Flag (p h : ℕ) [NeZero p] := ↥((Finset.univ : Finset (ZMod p)).powersetCard h)

theorem flag_card (L : Flag p h) : L.val.card = h := (Finset.mem_powersetCard.mp L.property).2

theorem flag_count (p h : ℕ) [NeZero p] : Fintype.card (Flag p h) = p.choose h := by
  simp [Flag,ZMod.card]

abbrev Noise {ι : Type*} (L : ι → Flag p h) := (i : ι) → ↥(L i).val

theorem noise_card {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → Flag p h) : Fintype.card (Noise L) = h^Fintype.card ι := by
  simp only [Noise,Fintype.card_pi,Fintype.card_coe,flag_card,Finset.prod_const,Finset.card_univ]

theorem noise_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : 0 < h) (L : ι → Flag p h) : Nonempty (Noise L) :=
  Fintype.card_pos_iff.mp ((noise_card L).symm ▸ pow_pos hh _)

def conditional {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : 0 < h) (L : ι → Flag p h)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) := by
  letI := noise_nonempty hh L
  exact KrausChannel.uniformUnitary (fun y : Noise L => U (fun i => (y i).val))

theorem character {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → Flag p h) (v : ι → ZMod p) :
    (∑ y : Noise L, ZMod.stdAddChar (∑ i, (y i).val * v i))/(Fintype.card (Noise L):ℂ) =
      ∏ i, ListMoment.coefficient h (L i) (v i) := by
  have addchar (s : Finset ι) (f : ι → ZMod p) : ZMod.stdAddChar (∑ i ∈ s, f i) =
      ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih => simp [his,AddChar.map_add_eq_mul,ih]
  simp_rw [addchar]
  rw [←Fintype.prod_sum (fun i (y : ↥(L i).val) => ZMod.stdAddChar (y.val*v i))]
  simp only [ListMoment.coefficient,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,noise_card,Nat.cast_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.sum_coe_sort (L i).val (fun x => ZMod.stdAddChar (x*v i))]
  simp only [mul_comm]

/-- The exact fixed-list Kraus channel has the physical Fourier coefficient
needed for random-list attenuation, including zero frequencies. -/
theorem action {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : 0<h) (L : ι → Flag p h)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) (W : (ι → ZMod p) → Matrix d d ℂ)
    (hc : ∀ y v, (U y : Matrix d d ℂ)ᴴ*W v*(U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v) (X : Matrix d d ℂ) (v : ι → ZMod p) :
    (((conditional hh L U).map X)*W v).trace =
      (∏ i, ListMoment.coefficient h (L i) (v i))*(X*W v).trace := by
  letI := noise_nonempty hh L
  have each (y : ι → ZMod p) :
      ((U y : Matrix d d ℂ)*X*(U y : Matrix d d ℂ)ᴴ*W v).trace =
        ZMod.stdAddChar (∑ i,y i*v i)*(X*W v).trace := by
    calc
      _ = (X*((U y : Matrix d d ℂ)ᴴ*W v*(U y : Matrix d d ℂ))).trace := by
        rw [show (U y : Matrix d d ℂ)*X*(U y : Matrix d d ℂ)ᴴ*W v =
          (U y : Matrix d d ℂ)*(X*((U y : Matrix d d ℂ)ᴴ*W v)) by simp only [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc]; simp
  simp only [conditional,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,each,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast]
  rw [←character L v]
  simp only [←mul_assoc,←Finset.sum_mul,←Finset.mul_sum]
  ring

theorem pair_entry {F Y : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype Y] [Nonempty Y]
    (A : F → Y → unitary (Matrix d d ℂ)) (X : Matrix d d ℂ) (a b : F) (i j : d) :
    ((pairChannel A).map X) (a,i) (b,j) = if a=b then (Fintype.card F:ℂ)⁻¹ *
      ((KrausChannel.uniformUnitary (A a)).map X) i j else 0 := by
  rw [pairChannel,Flagged.channel_entry]
  split_ifs with eq
  · subst b
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a]
    · simp only [prob,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_apply,
        Matrix.smul_apply,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_inv,Complex.ofReal_natCast,
        Fintype.card_prod,Nat.cast_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      simp only [if_true,Complex.ofReal_mul,Complex.ofReal_natCast,mul_inv_rev,one_div]
      ring
    · intro c _ hca
      simp [hca]
    · simp
  · rfl
/-- A bound on the mean conditional deficit of the listed true outputs bounds
the actual Holevo information of the channel with orthogonal list flags. -/
theorem pair_holevo {F Y : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype Y] [Nonempty Y]
    [Nonempty d] (A : F → Y → unitary (Matrix d d ℂ)) (R : ℝ)
    (bound : ∀ ρ : DensityMatrix d, (∑ f, (Real.log (Fintype.card d)-
      ((KrausChannel.uniformUnitary (A f)).output ρ).vonNeumann)/(Fintype.card F:ℝ)) ≤ R) :
    (pairChannel A).holevo ≤ R := by
  let w := prob F
  let T := pairChannel A
  let s := fun f ρ => (KrausChannel.uniformUnitary (A f)).output ρ
  have hw (f : F) : 0 ≤ w f := inv_nonneg.mpr (Nat.cast_nonneg _)
  have entropy (ρ : DensityMatrix d) : (T.output ρ).vonNeumann =
      shannon w+∑ f, w f*(s f ρ).vonNeumann := by
    apply FlagEntropy.entropy_of_flags w hw (prob_sum _) (fun f => s f ρ) (T.output ρ)
    · intro f i j
      simp only [T,s,KrausChannel.output_matrix,pair_entry,if_true,w,prob,Complex.ofReal_inv,Complex.ofReal_natCast]
    · intro f f' h i j
      simp only [KrausChannel.output_matrix,T,pair_entry,if_neg h]
  let hi := shannon w+Real.log (Fintype.card d)
  have avg (t : ℝ) : (∑ f : F, w f*t) = t := by rw [←Finset.sum_mul,prob_sum,one_mul]
  have raw := FlagEntropy.range_holevo T (hi-R) hi (fun ρ => by
    rw [entropy ρ]
    have lo : (∑ f,w f*(Real.log (Fintype.card d)-(s f ρ).vonNeumann)) ≤ R := by
      simpa only [w,prob,div_eq_inv_mul,s] using bound ρ
    simp only [mul_sub,Finset.sum_sub_distrib,avg] at lo
    have up := Finset.sum_le_sum (s:=Finset.univ) (fun f _ => mul_le_mul_of_nonneg_left
      (s f ρ).vonNeumann_le_log_dim (hw f))
    rw [avg] at up
    dsimp [hi]; constructor <;> linarith only [lo,up])
  linarith only [raw]

end Nonadditivity.SubsetCapacity
end
end

/- CapacityGap.Dilation -/
section
/-! The multiplier flags and the finite Kraus channel of the Nonadditive construction. -/

noncomputable section
namespace Nonadditivity.Dilation

open Channels
open scoped Matrix

variable {p h : ℕ} [Fact p.Prime]

/-- Distinct interval indices produce distinct field elements when \(h\le p\). -/
def symbolEmbedding (hhp : h ≤ p) (a : (ZMod p)ˣ) : Fin h ↪ ZMod p where
  toFun i := (a : ZMod p) * (i.val : ZMod p)
  inj' := by
    intro i j eq
    have hc : (i.val : ZMod p) = (j.val : ZMod p) := mul_left_cancel₀ a.ne_zero eq
    apply Fin.ext
    simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hhp),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hhp)] using congrArg ZMod.val hc

/-- The support of the hidden symbol reported by a multiplier flag. -/
def symbols (hhp : h ≤ p) (a : (ZMod p)ˣ) : Finset (ZMod p) :=
  Finset.univ.map (symbolEmbedding hhp a)

@[simp] theorem card_symbols (hhp : h ≤ p) (a : (ZMod p)ˣ) :
    (symbols hhp a).card = h := by simp [symbols]

def symbolEquiv (hhp : h ≤ p) (a : (ZMod p)ˣ) : Fin h ≃ ↥(symbols hhp a) :=
  Equiv.ofBijective
    (fun i => ⟨symbolEmbedding hhp a i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ eq => (symbolEmbedding hhp a).injective (congrArg Subtype.val eq),
      fun ⟨_, mem⟩ => by
        obtain ⟨i, _, eq⟩ := Finset.mem_map.mp mem
        exact ⟨i, Subtype.ext eq⟩⟩

@[simp] theorem symbolEquiv_val (hhp : h ≤ p) (a : (ZMod p)ˣ) (i : Fin h) :
    (symbolEquiv hhp a i).val = (a : ZMod p) * (i.val : ZMod p) := rfl

end Nonadditivity.Dilation
end
end

/- CapacityGap.DilationMoment -/
section
/-! Fourier attenuation for a uniformly dilated interval. -/

noncomputable section
namespace Nonadditivity.Dilation

open Finset
open scoped ComplexConjugate Matrix

variable {p h : ℕ} [Fact p.Prime]

theorem expected_normalized_purity {ι d : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [DecidableEq d] [Nonempty d] (hh : 0 < h) (hhp : h ≤ p)
    (W : (ι → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (ι → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ v z, ((W v)ᴴ * W z).trace = if v = z then (Fintype.card d : ℂ) else 0)
    (ρ : Entropy.DensityMatrix d) (σ : (ι → (ZMod p)ˣ) → Entropy.DensityMatrix d)
    (hfourier : ∀ A v, ((σ A).matrix * W v).trace =
      (∏ i, coefficient h (A i) (v i)) * (ρ.matrix * W v).trace) :
    (∑ A, ((Fintype.card d : ℝ) * (σ A).purity) / (Fintype.card (ZMod p)ˣ : ℝ) ^ Fintype.card ι) =
    ∑ v : ι → ZMod p, (((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))) ^
      (Finset.univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix * W v).trace := by
  classical
  let C : ℝ := Fintype.card (ZMod p)ˣ
  let num := fun v : ι → ZMod p => Complex.normSq (ρ.matrix * W v).trace
  have parseval (A) := MaskedPurity.parseval W hcard horth (σ A)
  simp_rw [parseval, Finset.sum_div, hfourier, Complex.normSq_mul, map_prod]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have distribute (A : ι → (ZMod p)ˣ) :
      ((∏ i, Complex.normSq (coefficient h (A i) (v i))) * num v) / C ^ Fintype.card ι =
      (∏ i, Complex.normSq (coefficient h (A i) (v i)) / C) * num v := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    ring
  change (∑ A : ι → (ZMod p)ˣ,
    ((∏ i, Complex.normSq (coefficient h (A i) (v i))) * num v) / C ^ Fintype.card ι) = _
  simp_rw [distribute]
  rw [← Finset.sum_mul, independent_multipliers hh hhp v]

end Nonadditivity.Dilation
end
end

/- CapacityGap.DilationCapacity -/
section
/-! The Holevo converse for a public multiplier and a hidden interval sample. -/

noncomputable section
namespace Nonadditivity.Dilation

open Channels Entropy
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]

/-- After conditioning on a multiplier, the hidden symbol is uniform on its
reported interval of \(h\) field elements. -/
private def supportFlag (hhp : h ≤ p) (a : (ZMod p)ˣ) : SubsetCapacity.Flag p h :=
  ⟨symbols hhp a, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_symbols hhp a⟩⟩

private theorem support_coefficient (hhp : h ≤ p) (a : (ZMod p)ˣ) (v : ZMod p) :
    ListMoment.coefficient h (supportFlag hhp a).val v = coefficient h a v := by
  simp [ListMoment.coefficient, supportFlag, symbols, symbolEmbedding, coefficient] <;> rfl

/-- The conjugated physical channel has the entropy of the unconjugated
channel on the conjugate input. The equivalence enumerates the actual
interval with the sender's hidden index. -/
private theorem conditional_entropy {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty d]
    (hh : 0 < h) (hhp : h ≤ p) (A : ι → (ZMod p)ˣ)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) (ρ : DensityMatrix d) :
    letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
    ((KrausChannel.uniformUnitary (fun r : ι → Fin h =>
      BellOutput.conjugateUnitary (U (word A r)))).output ρ).vonNeumann =
      ((SubsetCapacity.conditional hh (fun i => supportFlag hhp (A i)) U).output ρ.conjugate).vonNeumann := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  let L := fun i => supportFlag hhp (A i)
  let E : (ι → Fin h) ≃ SubsetCapacity.Noise L := Equiv.piCongrRight fun i => symbolEquiv hhp (A i)
  let S := KrausChannel.uniformUnitary (fun r : ι → Fin h => BellOutput.conjugateUnitary (U (word A r)))
  let T := (SubsetCapacity.conditional hh L U).conjugate
  have same (r : ι → Fin h) : S.kraus r = T.kraus (E r) := by
    ext i j : 1
    change (Real.sqrt (1 / (Fintype.card (ι → Fin h) : ℝ)) : ℂ) * star ((U (word A r) : Matrix d d ℂ) i j) =
      star ((Real.sqrt (1 / (Fintype.card (SubsetCapacity.Noise L) : ℝ)) : ℂ) *
        ((U (fun k => ((E r) k).val) : Matrix d d ℂ) i j))
    rw [← Fintype.card_congr E, star_mul', Complex.star_def, Complex.conj_ofReal]
    rfl
  have eq : S.output ρ = T.output ρ :=
    DensityMatrix.ext (KrausChannel.map_eq_of_kraus_equiv T S E.symm same ρ.matrix)
  change (S.output ρ).vonNeumann = _
  rw [eq]
  exact KrausChannel.conjugate_output_entropy_all _ _

/-- Jensen's inequality converts a mean normalized purity estimate for any
uniformly flagged ensemble into an upper bound on its mean entropy deficit. -/
private theorem mean_deficit {F : Type*} [Fintype F] [Nonempty F] [Nonempty d]
    (σ : F → DensityMatrix d) (R : ℝ)
    (purity : (∑ a, (Fintype.card d : ℝ) * (σ a).purity / (Fintype.card F : ℝ)) ≤ Real.exp R) :
    (∑ a, (Real.log (Fintype.card d) - (σ a).vonNeumann) / (Fintype.card F : ℝ)) ≤ R := by
  let w := SubsetCapacity.prob F
  let P (a : F) := (Fintype.card d : ℝ) * (σ a).purity
  have hw (a : F) : 0 < w a := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hp (a : F) : 0 < P a := mul_pos hd (σ a).purity_pos
  have bound : (∑ a, w a * P a) ≤ Real.exp R := by
    simpa only [w, P, SubsetCapacity.prob, div_eq_inv_mul] using purity
  have jensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (p := P)
    (fun a _ => (hw a).le) (SubsetCapacity.prob_sum F) (fun a _ => hp a)
  calc
    _ ≤ ∑ a, w a * Real.log (P a) := by
      apply Finset.sum_le_sum
      intro a _
      rw [div_eq_inv_mul, show Real.log (P a) = _ from Real.log_mul hd.ne' (σ a).purity_pos.ne']
      exact mul_le_mul_of_nonneg_left (by linarith only [(σ a).vonNeumann_ge_neg_log_purity]) (hw a).le
    _ ≤ Real.log (∑ a, w a * P a) := jensen
    _ ≤ R := (Real.log_le_iff_le_exp (Finset.sum_pos (fun a _ => mul_pos (hw a) (hp a))
      Finset.univ_nonempty)).2 bound

/-- One system, of arbitrary total coordinate count, obeys the dilation
converse under its weighted Weyl moment bound. -/
theorem partner_holevo [Nonempty d] (hh : 0 < h) (hhp : h ≤ p)
    (S : PhysicalSprinkling.System p N d) (R : ℝ) (rad : ∀ ρ : DensityMatrix d,
      let u := ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))
      (∑ v, u ^ (Finset.univ.filter (fun i => v i ≠ 0)).card *
        Complex.normSq (ρ.matrix * S.W v).trace) ≤ Real.exp R) :
    (partner hh S.U).holevo ≤ R := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  apply SubsetCapacity.pair_holevo _ R
  intro ρ
  simp_rw [conditional_entropy hh hhp]
  let L (A : Fin N → (ZMod p)ˣ) := fun i => supportFlag hhp (A i)
  let σ := fun A => (SubsetCapacity.conditional hh (L A) S.U).output ρ.conjugate
  apply mean_deficit σ R
  have physical (A v) : ((σ A).matrix * S.W v).trace =
      (∏ i, coefficient h (A i) (v i)) * (ρ.conjugate.matrix * S.W v).trace := by
    simpa only [σ, KrausChannel.output_matrix, L, support_coefficient] using
      SubsetCapacity.action hh (L A) S.U S.W S.conj ρ.conjugate.matrix v
  have equality := expected_normalized_purity hh hhp S.W S.card S.orth ρ.conjugate σ physical
  simpa only [Fintype.card_fun, Nat.cast_pow] using equality.le.trans (rad ρ.conjugate)

end Nonadditivity.Dilation
end
end

/- CapacityGap.SubsetPowers -/
section
/-! Uniform per-use Holevo estimates for the physical list channel. -/
noncomputable section
namespace Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo LocalChart
open scoped Matrix ComplexOrder Classical
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Tensor powers of the uniform flag–sample channel can flatten flags and
samples independently. The equality is for the actual Holevo quantity. -/
theorem pair_power {F Y C Z : Type*} [Fintype F] [DecidableEq F] [Nonempty F]
    [Fintype Y] [Nonempty Y] [Fintype C] [DecidableEq C] [Nonempty C] [Fintype Z] [Nonempty Z]
    [Nonempty d] (A : F → Y → unitary (Matrix d d ℂ)) (n : ℕ)
    (f : (Fin (n+1) → F) ≃ C) (y : (Fin (n+1) → Y) ≃ Z)
    (B : C → Z → unitary (Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ))
    (tensor : ∀ t r (a b : Fin (n+1) → d), (B (f t) (y r) : Matrix _ _ ℂ) a b = ∏ j,(A (t j) (r j) : Matrix d d ℂ) (a j) (b j)) :
    (positiveTensorPower (pairChannel A) n).holevo = (pairChannel B).holevo := by
  let K := F × Y
  let I := Fin (n+1)
  let D := I → d
  let U := fun k : K => A k.1 k.2
  let V := fun k : I → K => B (f (fun j => (k j).1)) (y (fun j => (k j).2))
  let E := (Equiv.arrowProdEquivProdArrow I (fun _ => F) (fun _ => Y)).trans (f.prodCongr y)
  have nonneg (k : K) : 0 ≤ prob K k := by dsimp [prob]; positivity
  let T := Flagged.independentChannel (prob K) nonneg (prob_sum _) Prod.fst id V
  have first : (positiveTensorPower (pairChannel A) n).holevo = T.holevo :=
    TensorFlags.power_holevo (prob K) nonneg (prob_sum _) U Prod.fst n V
      (fun k a b => tensor _ _ a b)
  rw [first]
  let eo := f.prodCongr (Equiv.refl D)
  rw [←KrausChannel.holevo_reindex T (Equiv.refl D) eo]
  apply KrausChannel.holevo_eq_of_map_eq
  intro X
  apply (KrausChannel.map_eq_of_kraus_equiv _ _ E ?_ X).symm
  intro k
  ext a b : 1
  rcases a with ⟨c,i⟩
  change (pairChannel B).kraus k (c,i) b = T.kraus (E.symm k) (f.symm c,i) b
  rw [pairChannel,TensorFlags.flagged_kraus]
  dsimp only [T,Flagged.independentChannel]
  rw [TensorFlags.flagged_kraus]
  have equalF : (Prod.fst ∘ (E.symm k)) = f.symm k.1 := rfl
  have equalU : V (id ∘ (E.symm k)) = B k.1 k.2 := by
    change B (f (f.symm k.1)) (y (y.symm k.2))=_
    rw [f.apply_symm_apply,y.apply_symm_apply]
  have pf : prob (C × Z) k = ∏ j, prob K (E.symm k j) := by
    simp only [prob,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.card_prod,←Fintype.card_congr f,
      ←Fintype.card_congr y,Fintype.card_fun,Nat.cast_mul,Nat.cast_pow,inv_pow]
    simp only [I,K,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,mul_pow]
  rw [equalF,equalU,pf]
  simp only [f.symm.injective.eq_iff]


end Nonadditivity.SubsetCapacity
end
end

/- CapacityGap.DilationPowers -/
section
/-! All-blocklength upper rate for the same finite dilation channel. -/

noncomputable section
namespace Nonadditivity.Dilation

open Entropy Channels RegularizedHolevo LocalChart
open scoped Matrix ComplexOrder Classical

variable {p g m h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d]

/-- The finite tensor power has the same Holevo information as one flagged
channel on the flattened register of multipliers and hidden interval indices. -/
theorem partner_power [Nonempty d] (hh : 0 < h)
    (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) (n : ℕ)
    (S : PhysicalSprinkling.System p ((n + 1) * m) (Fin (n + 1) → d))
    (tensor : ∀ v (a b : Fin (n + 1) → d), (S.U v : Matrix _ _ ℂ) a b =
      ∏ j, (U (BlockCoordinates.blocks (n + 1) m v j) : Matrix d d ℂ) (a j) (b j)) :
    (positiveTensorPower (partner hh U) n).holevo = (partner hh S.U).holevo := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  let f := (ChartPresentation.reshape (ZMod p)ˣ (n + 1) m).symm
  let y := (ChartPresentation.reshape (Fin h) (n + 1) m).symm
  apply SubsetCapacity.pair_power _ n f y
  intro t r a b
  have block : BlockCoordinates.blocks (p := p) (n + 1) m (word (f t) (y r)) =
      fun j => word (t j) (r j) := by
    funext j i
    let site := finProdFinEquiv (j, i)
    have at_site {D : Type} (v : Fin (n + 1) → Fin m → D) :
        (ChartPresentation.reshape D (n + 1) m).symm v site = v j i :=
      congrFun (congrFun ((ChartPresentation.reshape D (n + 1) m).apply_symm_apply v) j) i
    change (f t site : ZMod p) * ((y r site).val : ZMod p) =
      (t j i : ZMod p) * ((r j i).val : ZMod p)
    rw [at_site t, at_site r]
  change (starRingEnd ℂ) ((S.U (word (f t) (y r)) : Matrix _ _ ℂ) a b) =
    ∏ j, (starRingEnd ℂ) ((U (word (t j) (r j)) : Matrix d d ℂ) (a j) (b j))
  rw [tensor, block, map_prod]

end Nonadditivity.Dilation
end
end


