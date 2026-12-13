-- Prove2me | Definitions.hex_9d.hex_c8.Def_DVExtension
-- name    : DVExtension
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:41:47.421714+00:00
-- url     : https://prove2.me/theorems/9dc8eafe-6c88-544c-bb0a-918e63f07d01
-- title:
--   A square mixed-unitary extension and its Choi code
-- statement:
--   A padded isometry, a complementary channel and a finite unitary average extend the original data map to a square channel. The accompanying transformations of the Choi tables preserve exact rational descriptions and the required output estimates.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.PaddedDilation, Delayed.Proof.ComplementState, Delayed.Proof.MixedClosure, Delayed.Proof.Depolarize.

import Definitions.hex_83.hex_5b.Def_DVBranches
import Definitions.hex_5d.hex_4c.Def_DVChannels
import Definitions.hex_3d.hex_92.Def_DVEntropy
import Definitions.hex_ec.hex_0f.Def_DVRational
import Definitions.hex_b7.hex_a2.Def_DVTables
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Abel

section

/- Delayed.Proof.PaddedDilation -/
/-!
# A finite unitary dilation with prescribed registers

A zero extension of the Kraus family allows a larger environment. The
Kraus operators are then the row blocks of a single set of orthonormal
columns. Their specified input positions need not be consecutive.
-/

set_option autoImplicit false
open Nonadditivity.Channels
open scoped Matrix

namespace Delayed.Proof

variable {ι D κ F : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [Fintype κ] [Fintype F]

theorem extend_kraus (T : KrausChannel ι D κ) (f : κ ↪ F) :
    ∃ S : KrausChannel ι D F, S.map = T.map := by
  let K := Function.extend f T.kraus (fun _ => 0)
  have hf (i : κ) : K (f i) = T.kraus i := f.injective.extend_apply T.kraus (fun _ => 0) i
  have hz (k : F) (hk : k ∉ Set.range f) : K k = 0 :=
    Function.extend_apply' T.kraus (fun _ => 0) k hk
  have h : ∑ k, (K k)ᴴ * K k = 1 := by
    rw [← T.complete]
    symm
    apply Fintype.sum_of_injective f f.injective
    · intro k hk
      simp [hz k hk]
    · intro i
      rw [hf]
  refine ⟨⟨K, h⟩, ?_⟩
  funext X
  symm
  change T.map X = ∑ k, K k * X * (K k)ᴴ
  apply Fintype.sum_of_injective f f.injective
  · intro k hk
    simp [hz k hk]
  · intro i
    rw [hf]

variable [DecidableEq D] [DecidableEq F]

theorem kraus_columns (T : KrausChannel ι D F) (e : ι ↪ F × D) :
    ∃ U : unitary (Matrix (F × D) (F × D) ℂ),
      ∀ k, (U : Matrix (F × D) (F × D) ℂ).submatrix (Prod.mk k) e = T.kraus k := by
  let V : Matrix (F × D) ι ℂ := Matrix.of fun a i => T.kraus a.1 a.2 i
  have hV : Vᴴ * V = 1 := by
    rw [← T.complete]
    ext i j : 1
    simp only [V, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Matrix.sum_apply]
  obtain ⟨U, hU⟩ := complete_columns V hV e
  refine ⟨U, fun k => ?_⟩
  ext a i : 1
  exact hU i (k, a)

theorem padded_dilation (T : KrausChannel ι D κ) (e : ι ↪ F × D)
    (h : Fintype.card ι * Fintype.card D ≤ Fintype.card F) :
    ∃ U : unitary (Matrix (F × D) (F × D) ℂ), ∀ X,
      T.map X = ∑ k : F,
        let A := (U : Matrix (F × D) (F × D) ℂ).submatrix (Prod.mk k) e
        A * X * Aᴴ := by
  obtain ⟨S, hS⟩ := exists_bounded_kraus T
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (ι × D) ≤ Fintype.card F by rwa [Fintype.card_prod])
  obtain ⟨R, hR⟩ := extend_kraus S f
  obtain ⟨U, hU⟩ := kraus_columns R e
  refine ⟨U, fun X => ?_⟩
  rw [← hS, ← hR]
  simp only [hU, KrausChannel.map]

end Delayed.Proof

end

section

/- Delayed.Proof.ComplementState -/
/-!
# The state assigned to the unused input coordinates

The image of the identity is bounded by the number of Kraus operators
times the identity. This proves positivity without making any choice
of the unspecified columns of a unitary completion.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels
open scoped Matrix ComplexOrder MatrixOrder

namespace Delayed.Proof

variable {ι D κ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Fintype κ]

/-- The contraction estimate also holds on the other space of a rectangular matrix. -/
theorem row_contraction (A : Matrix D ι ℂ) (h : Aᴴ * A ≤ 1) : A * Aᴴ ≤ 1 := by
  have h₁ := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).mul_mul_conjTranspose_same A
  have h₂ := Matrix.posSemidef_self_mul_conjTranspose (1 - A * Aᴴ)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose] at h₂
  have he : (1 - A * Aᴴ) * (1 - A * Aᴴ) + A * (1 - Aᴴ * A) * Aᴴ = 1 - A * Aᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  exact sub_nonneg.mp (he ▸ (h₂.add h₁).nonneg)

theorem map_one_le (T : KrausChannel ι D κ) :
    T.map 1 ≤ (Fintype.card κ : ℂ) • (1 : Matrix D D ℂ) := by
  calc
    _ ≤ ∑ _ : κ, (1 : Matrix D D ℂ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Matrix.mul_one]
      apply row_contraction
      rw [← T.complete]
      exact Finset.single_le_sum
        (f := fun j => (T.kraus j)ᴴ * T.kraus j)
        (fun j _ => (Matrix.posSemidef_conjTranspose_mul_self _).nonneg) (Finset.mem_univ k)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]

theorem exists_complement_state (T : KrausChannel ι D κ) {f : ℕ}
    (hf : Fintype.card ι * Fintype.card D ≤ f)
    (h : Fintype.card ι < Fintype.card D * f) :
    ∃ γ : DensityMatrix D,
      ((Fintype.card D * f - Fintype.card ι : ℕ) : ℂ) • γ.matrix =
        (f : ℂ) • (1 : Matrix D D ℂ) - T.map 1 := by
  obtain ⟨S, hS⟩ := exists_bounded_kraus T
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (ι × D) ≤ Fintype.card (Fin f) by simpa using! hf)
  obtain ⟨R, hR⟩ := extend_kraus S e
  let M := (f : ℂ) • (1 : Matrix D D ℂ) - T.map 1
  let m := Fintype.card D * f - Fintype.card ι
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt h).ne'
  have hp : M.PosSemidef := by
    have hr := map_one_le R
    rw [hR, hS, Fintype.card_fin] at hr
    exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hr)
  have ht : M.trace = (m : ℂ) := by
    unfold M
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      T.trace_map, Matrix.trace_one, smul_eq_mul]
    unfold m
    rw [Nat.cast_sub h.le, Nat.cast_mul, mul_comm (f : ℂ)]
  have hn : 0 ≤ (m : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    simp only [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im, and_true]
    positivity
  refine ⟨⟨(m : ℂ)⁻¹ • M, hp.smul hn, ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, ht, smul_eq_mul, inv_mul_cancel₀ hm]
  · exact smul_inv_smul₀ hm M

end Delayed.Proof

end

section

/- Delayed.Proof.MixedClosure -/
/-!
# Finite mixtures of unitary conjugations

The extension in Theorem 1 composes and tensors several such mixtures.
All equalities below hold on the full matrix space, independently of the
chosen Kraus families.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped Kronecker

namespace Delayed.Proof

variable {ι μ κ η K : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  [Fintype κ] [Fintype η] [Fintype K]

/-- Relabel an arbitrary finite mixture using the initial segment in the definition. -/
theorem mixedUnitary_of_mixture {T : KrausChannel ι ι κ}
    (w : K → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (U : K → unitary (Matrix ι ι ℂ)) (heq : T.map = (randomUnitary w hw hs U).map) :
    mixedUnitary T := by
  let e := (Fintype.equivFin K).symm
  refine ⟨Fintype.card K, fun i => w (e i), fun i => hw (e i),
    (e.sum_comp w).trans hs, fun i => U (e i), ?_⟩
  funext X
  rw [heq, randomUnitary_map, randomUnitary_map]
  exact (e.sum_comp (fun i => (w i : ℂ) •
    ((U i : Matrix ι ι ℂ) * X * (U i : Matrix ι ι ℂ).conjTranspose))).symm

theorem mixedUnitary_randomUnitary (w : K → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (U : K → unitary (Matrix ι ι ℂ)) :
    mixedUnitary (randomUnitary w hw hs U) :=
  mixedUnitary_of_mixture w hw hs U rfl

theorem mixedUnitary_uniformUnitary [Nonempty K] (U : K → unitary (Matrix ι ι ℂ)) :
    mixedUnitary (uniformUnitary U) := by
  unfold uniformUnitary
  exact mixedUnitary_randomUnitary _ _ _ U

theorem mixedUnitary_unitaryChannel (U : unitary (Matrix ι ι ℂ)) :
    mixedUnitary (unitaryChannel U) := by
  refine mixedUnitary_of_mixture (fun _ : Unit => 1) (fun _ => zero_le_one)
    (by simp) (fun _ => U) ?_
  funext X
  simp [randomUnitary_map]

theorem mixedUnitary_identity : mixedUnitary (identity : KrausChannel ι ι Unit) :=
  mixedUnitary_unitaryChannel (1 : unitary (Matrix ι ι ℂ))

private theorem sum_product_weights {p : κ → ℝ} {q : η → ℝ}
    (hp : ∑ k, p k = 1) (hq : ∑ l, q l = 1) :
    ∑ z : κ × η, p z.1 * q z.2 = 1 := by
  simp only [Fintype.sum_prod_type, ← Finset.mul_sum, hq, mul_one, hp]

/-- Choose the two unitaries independently, applying the right channel first. -/
theorem mixedUnitary_comp {S : KrausChannel ι ι η} {T : KrausChannel ι ι κ}
    (hS : mixedUnitary S) (hT : mixedUnitary T) : mixedUnitary (S.comp T) := by
  obtain ⟨m, q, hq, hqs, V, hV⟩ := hS
  obtain ⟨n, p, hp, hps, U, hU⟩ := hT
  refine mixedUnitary_of_mixture (fun z : Fin n × Fin m => p z.1 * q z.2)
    (fun z => mul_nonneg (hp _) (hq _)) (sum_product_weights hps hqs)
    (fun z => V z.2 * U z.1) ?_
  refine Eq.trans (b := ((randomUnitary q hq hqs V).comp (randomUnitary p hp hps U)).map) ?_ ?_
  · funext X
    rw [KrausChannel.comp_map, KrausChannel.comp_map, hV, hU]
  · apply congrArg KrausChannel.map
    apply KrausChannel.ext
    funext z
    simp only [comp, randomUnitary, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Real.sqrt_mul (hp z.1), Complex.ofReal_mul]
    rfl

/-- Matrix units factor across the two spaces, so the tensor identity extends
from simple tensors to every joint input. -/
theorem mixedUnitary_tensor {T : KrausChannel ι ι κ} {S : KrausChannel μ μ η}
    (hT : mixedUnitary T) (hS : mixedUnitary S) : mixedUnitary (T.tensor S) := by
  obtain ⟨n, p, hp, hps, U, hU⟩ := hT
  obtain ⟨m, q, hq, hqs, V, hV⟩ := hS
  refine mixedUnitary_of_mixture (fun z : Fin n × Fin m => p z.1 * q z.2)
    (fun z => mul_nonneg (hp _) (hq _)) (sum_product_weights hps hqs)
    (fun z => tensorUnitary (U z.1) (V z.2)) ?_
  refine Eq.trans (b := ((randomUnitary p hp hps U).tensor (randomUnitary q hq hqs V)).map) ?_ ?_
  · apply map_eq_of_matrix_units
    rintro ⟨i, a⟩ ⟨j, b⟩
    have he := Matrix.single_kronecker_single i j a b (1 : ℂ) 1
    rw [one_mul] at he
    rw [← he, tensor_map, tensor_map, hU, hV]
  · apply congrArg KrausChannel.map
    apply KrausChannel.ext
    funext z
    simp only [tensor, randomUnitary, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Real.sqrt_mul (hp z.1), Complex.ofReal_mul]
    rw [mul_comm (Real.sqrt (q z.2) : ℂ)]
    rfl

end Delayed.Proof

end

section

/- Delayed.Proof.Depolarize -/
/-!
# Complete depolarization on a finite register

Transport the Weyl twirl to any finite nonempty register. Its formula on
all matrices also applies to the off-diagonal blocks of a joint input.
-/

open Nonadditivity Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy

namespace Delayed.Proof

variable {ι μ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  [Fintype κ]

/-- Changing the computational basis labels preserves a mixture of unitaries. -/
theorem mixedUnitary_reindex {T : KrausChannel ι ι κ}
    (h : mixedUnitary T) (e : ι ≃ μ) : mixedUnitary (T.reindex e e) := by
  obtain ⟨n, w, hw, hs, U, hU⟩ := h
  let V (i : Fin n) : unitary (Matrix μ μ ℂ) :=
    ⟨(U i : Matrix ι ι ℂ).submatrix e.symm e.symm, by
      apply Matrix.mem_unitaryGroup_iff'.mpr
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
        Unitary.coe_star_mul_self, Matrix.submatrix_one_equiv]⟩
  refine ⟨n, w, hw, hs, V, ?_⟩
  funext X
  obtain ⟨Y, rfl⟩ := (Matrix.reindex (α := ℂ) e e).surjective X
  rw [reindex_map, hU]
  exact (reindex_map (randomUnitary w hw hs U) e e Y).symm

private noncomputable def weylLabels (ι : Type) [Fintype ι] [Nonempty ι] :
    ZMod (Fintype.card ι) ≃ ι :=
  Fintype.equivOfCardEq (ZMod.card _)

/-- A Kraus realization of complete depolarization by a uniform Weyl twirl. -/
noncomputable def depolarize (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    KrausChannel ι ι (ZMod (Fintype.card ι) × ZMod (Fintype.card ι)) :=
  Weyl.depolarizingChannel.reindex (weylLabels ι) (weylLabels ι)

theorem mixedUnitary_depolarize (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    mixedUnitary (depolarize ι) := by
  apply mixedUnitary_reindex
  exact mixedUnitary_randomUnitary Weyl.uniformWeight Weyl.uniformWeight_nonneg
    Weyl.uniformWeight_sum Weyl.family

/-- The output on an arbitrary matrix is its trace times the uniform state. -/
theorem depolarize_map [Nonempty ι] (X : Matrix ι ι ℂ) :
    (depolarize ι).map X = X.trace • (maximallyMixed ι).matrix := by
  let e := weylLabels ι
  obtain ⟨Y, rfl⟩ := (Matrix.reindex (α := ℂ) e e).surjective X
  have ht : (Matrix.reindex e e Y).trace = Y.trace :=
    e.symm.sum_comp fun i => Y i i
  rw [depolarize, reindex_map, Weyl.depolarizingChannel_map, ht, Matrix.reindex_apply]
  simp only [Matrix.submatrix_smul, Pi.smul_apply, Matrix.submatrix_one_equiv]
  simp [maximallyMixed, smul_smul, div_eq_mul_inv]

end Delayed.Proof

end

section

/- Delayed.Proof.Environment -/
/-!
# Resetting the first register after a channel

Writing the partial trace as a controlled identity makes the matrix
formula and the mixed-unitary representation compatible on all inputs.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped Matrix

namespace Delayed.Proof

variable {F D κ : Type} [Fintype F] [DecidableEq F] [Fintype D] [DecidableEq D] [Fintype κ]

noncomputable def dataPart (S : KrausChannel (F × D) (F × D) κ) :
    KrausChannel (F × D) D (κ × F × Unit) :=
  (controlled (fun _ : F => (identity : KrausChannel D D Unit))).comp S

theorem dataPart_map (S : KrausChannel (F × D) (F × D) κ) (X : Matrix (F × D) (F × D) ℂ) :
    (dataPart S).map X = ∑ k : F, selector k * S.map X * (selector k)ᴴ := by
  rw [dataPart, KrausChannel.comp_map, controlled_map]
  simp only [identity_map]

theorem mixedUnitary_dataPart [Nonempty F] {S : KrausChannel (F × D) (F × D) κ}
    (hS : mixedUnitary S) : mixedUnitary (prependFlat F (dataPart S)) := by
  have h := mixedUnitary_comp
    (mixedUnitary_tensor (mixedUnitary_depolarize F) mixedUnitary_identity) hS
  obtain ⟨n, p, hp, hs, U, hu⟩ := h
  refine ⟨n, p, hp, hs, U, ?_⟩
  rw [← hu]
  funext X
  rw [prependFlat_map, dataPart_map, KrausChannel.comp_map, reset_first_map _ depolarize_map]

theorem dataPart_unitary_one (U : unitary (Matrix (F × D) (F × D) ℂ)) :
    (dataPart (unitaryChannel U)).map 1 = (Fintype.card F : ℂ) • (1 : Matrix D D ℂ) := by
  have hU : (U : Matrix (F × D) (F × D) ℂ) * (U : Matrix (F × D) (F × D) ℂ)ᴴ = 1 :=
    Unitary.coe_mul_star_self U
  rw [dataPart_map, unitaryChannel_map, Matrix.mul_one, hU]
  simp only [Matrix.mul_one, selector_mul_adjoint, if_true, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem selected_columns (U : Matrix (F × D) (F × D) ℂ)
    (e : ι ↪ F × D) (k : F) :
    selector k * U * (1 : Matrix (F × D) (F × D) ℂ).submatrix id e =
      U.submatrix (Prod.mk k) e := by
  change selector k * U * (1 : Matrix (F × D) (F × D) ℂ).submatrix
    (Equiv.refl (F × D)) e = _
  rw [Matrix.mul_submatrix_one]
  ext a i : 1
  simp [selector, Matrix.mul_apply]

omit [DecidableEq ι] in
theorem dataPart_embedded (U : unitary (Matrix (F × D) (F × D) ℂ))
    (e : ι ↪ F × D) (X : Matrix ι ι ℂ) :
    let J := (1 : Matrix (F × D) (F × D) ℂ).submatrix id e
    (dataPart (unitaryChannel U)).map (J * X * Jᴴ) =
      ∑ k : F,
        let A := (U : Matrix (F × D) (F × D) ℂ).submatrix (Prod.mk k) e
        A * X * Aᴴ := by
  dsimp only
  rw [dataPart_map, unitaryChannel_map]
  apply Finset.sum_congr rfl
  intro k _
  rw [← selected_columns _ e k]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Before averaging over the complement, the data channel already has
the required action on the embedded subspace and on the identity. -/
theorem exists_dataPart [Nonempty F] (E : KrausChannel ι D κ) (e : ι ↪ F × D)
    (hf : Fintype.card ι * Fintype.card D ≤ Fintype.card F) :
    let J := (1 : Matrix (F × D) (F × D) ℂ).submatrix id e
    ∃ S : KrausChannel (F × D) D (Unit × F × Unit),
      mixedUnitary (prependFlat F S) ∧
      S.map 1 = (Fintype.card F : ℂ) • (1 : Matrix D D ℂ) ∧
      ∀ X, S.map (J * X * Jᴴ) = E.map X := by
  obtain ⟨U, hU⟩ := padded_dilation E e hf
  refine ⟨dataPart (unitaryChannel U), mixedUnitary_dataPart (mixedUnitary_unitaryChannel U),
    dataPart_unitary_one U, fun X => ?_⟩
  exact (dataPart_embedded U e X).trans (hU X).symm

end Delayed.Proof

end

section

/- Delayed.Proof.SubspaceAverage -/
/-!
# Averaging over a complementary subspace

Extend each unitary on the complement by the identity on the input
subspace. Giving the two signs of the complement unitary equal weight
removes both cross terms and leaves the two diagonal blocks unchanged.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel Nonadditivity.Entropy
open scoped Matrix

namespace Delayed.Proof

variable {B ι C : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]
  [Fintype C] [DecidableEq C]

private noncomputable def complementUnitary (J : Matrix B ι ℂ) (K : Matrix B C ℂ)
    (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1) (ho : Jᴴ * K = 0)
    (hs : J * Jᴴ + K * Kᴴ = 1) (U : unitary (Matrix C C ℂ)) :
    unitary (Matrix B B ℂ) := by
  let V := J * Jᴴ + K * (U : Matrix C C ℂ) * Kᴴ
  have ho' : Kᴴ * J = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose ho
  have hJ : Jᴴ * V = Jᴴ := by
    simp only [V, Matrix.mul_add, ← Matrix.mul_assoc, hj, ho, Matrix.one_mul,
      Matrix.zero_mul, add_zero]
  have hK : Kᴴ * V = (U : Matrix C C ℂ) * Kᴴ := by
    simp only [V, Matrix.mul_add, ← Matrix.mul_assoc, hk, ho', Matrix.one_mul,
      Matrix.zero_mul, zero_add]
  have hU : (U : Matrix C C ℂ)ᴴ * (U : Matrix C C ℂ) = 1 := Unitary.coe_star_mul_self U
  refine ⟨V, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change (J * Jᴴ + K * (U : Matrix C C ℂ) * Kᴴ)ᴴ * V = 1
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.add_mul, Matrix.mul_assoc, hJ, hK]
  rw [← Matrix.mul_assoc (U : Matrix C C ℂ)ᴴ, hU, Matrix.one_mul, hs]

omit [DecidableEq B] in
private theorem signed_pair (P Q X : Matrix B B ℂ) (w : ℝ) :
    ((w / 2 : ℝ) : ℂ) • ((P + Q) * X * (P + Q)ᴴ) +
      ((w / 2 : ℝ) : ℂ) • ((P - Q) * X * (P - Q)ᴴ) =
        (w : ℂ) • (P * X * Pᴴ + Q * X * Qᴴ) := by
  have h : (P + Q) * X * (P + Q)ᴴ + (P - Q) * X * (P - Q)ᴴ =
      (P * X * Pᴴ + Q * X * Qᴴ) + (P * X * Pᴴ + Q * X * Qᴴ) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul]
    abel
  rw [← smul_add, h, smul_add, ← add_smul, ← Complex.ofReal_add, add_halves]

/-- Preserve the first compression and depolarize the complement with its original trace. -/
theorem exists_subspace_average [Nonempty C] (J : Matrix B ι ℂ) (K : Matrix B C ℂ)
    (hj : Jᴴ * J = 1) (hk : Kᴴ * K = 1) (ho : Jᴴ * K = 0)
    (hs : J * Jᴴ + K * Kᴴ = 1) :
    ∃ (n : ℕ) (R : KrausChannel B B (Fin n)), mixedUnitary R ∧
      ∀ X, R.map X = J * (Jᴴ * X * J) * Jᴴ +
        ((Kᴴ * X * K).trace / (Fintype.card C : ℂ)) • (1 - J * Jᴴ) := by
  obtain ⟨m, p, hp, hsum, U, hU⟩ := mixedUnitary_depolarize C
  let w (z : Fin m × Bool) := p z.1 / 2
  have hw (z : Fin m × Bool) : 0 ≤ w z := div_nonneg (hp z.1) (by norm_num)
  have hw₁ : ∑ z, w z = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, add_halves, hsum]
  let V (z : Fin m × Bool) := complementUnitary J K hj hk ho hs
    (if z.2 then U z.1 else -U z.1)
  obtain ⟨n, q, hq, hq₁, W, hW⟩ := mixedUnitary_randomUnitary w hw hw₁ V
  refine ⟨n, randomUnitary q hq hq₁ W, mixedUnitary_randomUnitary q hq hq₁ W, fun X => ?_⟩
  have hpair (i : Fin m) :
      ∑ b : Bool, (w (i,b) : ℂ) • ((V (i,b) : Matrix B B ℂ) * X * (V (i,b) : Matrix B B ℂ)ᴴ) =
        (p i : ℂ) • (J * (Jᴴ * X * J) * Jᴴ) +
          K * ((p i : ℂ) • ((U i : Matrix C C ℂ) * (Kᴴ * X * K) * (U i : Matrix C C ℂ)ᴴ)) * Kᴴ := by
    simp only [Fintype.sum_bool, V, w, if_true, Bool.false_eq_true, if_false,
      complementUnitary, Unitary.coe_neg, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg]
    rw [signed_pair]
    simp only [smul_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
  have hdep := depolarize_map (Kᴴ * X * K)
  rw [hU, randomUnitary_map] at hdep
  have hcomp : K * Kᴴ = 1 - J * Jᴴ := by rw [← hs, add_sub_cancel_left]
  rw [← hW, randomUnitary_map, Fintype.sum_prod_type]
  simp_rw [hpair]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one,
    one_smul, ← Matrix.sum_mul, ← Matrix.mul_sum, hdep]
  simp only [maximallyMixed, Complex.ofReal_inv, Complex.ofReal_natCast,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_one, hcomp, div_eq_mul_inv, one_mul]

end Delayed.Proof

end

section

/- Delayed.Proof.SubspaceMap -/
/-!
# Evaluating the data map on the two diagonal blocks

These identities apply before the labels are introduced. The first
summand keeps the compressed input. The second depends only on the
weight outside the input subspace.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy
open scoped Matrix

namespace Delayed.Proof

variable {ι D B κ η : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
  [Fintype B] [DecidableEq B] [Fintype κ] [Fintype η]

/-- The image of the complementary projector is fixed by the action on
the identity and on the specified columns alone. -/
theorem complement_image (E : KrausChannel ι D κ) (S : KrausChannel B D η)
    (J : Matrix B ι ℂ) {m f : ℕ} (γ : DensityMatrix D)
    (hγ : (m : ℂ) • γ.matrix = (f : ℂ) • (1 : Matrix D D ℂ) - E.map 1)
    (hu : S.map 1 = (f : ℂ) • (1 : Matrix D D ℂ))
    (he : ∀ X, S.map (J * X * Jᴴ) = E.map X) :
    S.map (1 - J * Jᴴ) = (m : ℂ) • γ.matrix := by
  have hi := he 1
  rw [Matrix.mul_one] at hi
  change S.linearMap (1 - J * Jᴴ) = _
  rw [map_sub, hγ]
  exact congrArg₂ (· - ·) hu hi

theorem reset_blocks (E : KrausChannel ι D κ) (S : KrausChannel B D η)
    (J : Matrix B ι ℂ) {m f : ℕ} (hm : 0 < m) (γ : DensityMatrix D)
    (hγ : (m : ℂ) • γ.matrix = (f : ℂ) • (1 : Matrix D D ℂ) - E.map 1)
    (hu : S.map 1 = (f : ℂ) • (1 : Matrix D D ℂ))
    (he : ∀ X, S.map (J * X * Jᴴ) = E.map X) (X : Matrix ι ι ℂ) (w : ℂ) :
    S.map (J * X * Jᴴ + (w / (m : ℂ)) • (1 - J * Jᴴ)) = E.map X + w • γ.matrix := by
  rw [S.map_add, he, S.map_smul, complement_image E S J γ hγ hu he, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

end Delayed.Proof

end

section

/- Delayed.Proof.AveragedData -/
/-!
# The data channel after averaging the complementary subspace

The specified columns of the dilation implement the original channel.
After averaging, the remaining columns contribute only their total input
weight times the complementary state. Restoring the uniform environment
gives a mixed-unitary channel on the original enlarged space.
-/

open Nonadditivity.Channels Nonadditivity.Entropy
open scoped Matrix

namespace Delayed.Proof

theorem exists_averaged_data {ι D κ F C : Type} [Fintype ι] [DecidableEq ι]
    [Fintype D] [DecidableEq D] [Fintype κ] [Fintype F] [DecidableEq F] [Nonempty F]
    [Fintype C] [DecidableEq C] [Nonempty C]
    (E : KrausChannel ι D κ) (e : ι ⊕ C ≃ F × D)
    (hf : Fintype.card ι * Fintype.card D ≤ Fintype.card F) (γ : DensityMatrix D)
    (hγ : (Fintype.card C : ℂ) • γ.matrix = (Fintype.card F : ℂ) • (1 : Matrix D D ℂ) - E.map 1) :
    ∃ (n : ℕ) (A : KrausChannel (F × D) D (Fin n)), mixedUnitary (prependFlat F A) ∧
      ∀ X, A.map X = E.map (X.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) +
        (X.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).trace • γ.matrix := by
  let J := (1 : Matrix (F × D) (F × D) ℂ).submatrix id (e ∘ Sum.inl)
  let K := (1 : Matrix (F × D) (F × D) ℂ).submatrix id (e ∘ Sum.inr)
  let left : ι ↪ F × D := ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩
  obtain ⟨S, hS, hu, he⟩ := exists_dataPart E left hf
  obtain ⟨hj, hk, ho, hs⟩ := complement_coordinates e
  obtain ⟨m, R, hR, hr⟩ := exists_subspace_average J K hj hk ho hs
  let I := Fin m × Unit × F × Unit
  let A := (S.comp R).reindexKraus (Fintype.equivFin I)
  have hA (X : Matrix (F × D) (F × D) ℂ) : A.map X = S.map (R.map X) := by
    unfold A
    rw [KrausChannel.reindexKraus_map, KrausChannel.comp_map]
  refine ⟨Fintype.card I, A, ?_, fun X => ?_⟩
  · obtain ⟨n, w, hw, hw₁, V, hV⟩ := mixedUnitary_comp hS hR
    refine ⟨n, w, hw, hw₁, V, ?_⟩
    rw [← hV]
    funext X
    rw [prependFlat_map, hA, KrausChannel.comp_map, prependFlat_map]
  · have hJ : Jᴴ * X * J = X.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl) :=
      compress_matrix (e ∘ Sum.inl) X
    have hK : Kᴴ * X * K = X.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr) :=
      compress_matrix (e ∘ Sum.inr) X
    rw [hA, hr, reset_blocks E S J (show 0 < Fintype.card C from Fintype.card_pos) γ hγ hu he,
      hJ, hK]

end Delayed.Proof

end

section

/- Delayed.Proof.ComplementEntropy -/
/-!
# Entropy of the complementary output

Compare the channel image of the identity with zero in an eigenbasis
of the complementary state. The resulting diagonal inequalities hold
for each eigenvalue and hence give the bound at every Rényi order.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy
open scoped NNReal ComplexOrder

namespace Delayed.Proof

variable {ι D κ : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] [Fintype κ]

theorem complement_weight (T : KrausChannel ι D κ) (γ : DensityMatrix D)
    {m f : ℕ} (hγ : (m : ℂ) • γ.matrix = (f : ℂ) • (1 : Matrix D D ℂ) - T.map 1)
    (i : D) : (m : ℝ) * γ.weights i ≤ f := by
  let U := star γ.positive.isHermitian.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ _ U
  have hd : C γ.matrix = Matrix.diagonal (fun a => (γ.weights a : ℂ)) :=
    γ.positive.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hp : (C (T.map 1)).PosSemidef :=
    (T.map_posSemidef 1 Matrix.PosSemidef.one).mul_mul_conjTranspose_same (U : Matrix D D ℂ)
  have hi : 0 ≤ (C (T.map 1) i i).re := (Complex.nonneg_iff.mp hp.diag_nonneg).1
  have he := congrArg C hγ
  rw [map_smul, hd, map_sub, map_smul, map_one] at he
  have h := congrArg (fun M : Matrix D D ℂ => (M i i).re) he
  simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, Matrix.sub_apply,
    Matrix.one_apply_eq, mul_one, Complex.sub_re, Complex.natCast_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  exact h.le.trans (sub_le_self _ hi)

theorem complement_size {d D b f : ℕ} (hd : 0 < d) (hD : 2 * d ≤ D) (hf : b * D ≤ f) :
    f * d ≤ D * f - b := by
  have hbf : b ≤ f := (Nat.le_mul_of_pos_right b (by omega : 0 < D)).trans hf
  have hfd : f ≤ f * d := Nat.le_mul_of_pos_right f hd
  have h := Nat.mul_le_mul_right f hD
  rw [mul_assoc, mul_comm d f] at h
  omega

theorem complement_entropy (T : KrausChannel ι D κ) (γ : DensityMatrix D)
    {d f : ℕ} (hd : 0 < d) (hD : 2 * d ≤ Fintype.card D)
    (hf : Fintype.card ι * Fintype.card D ≤ f) (hf' : 0 < f)
    (hγ : ((Fintype.card D * f - Fintype.card ι : ℕ) : ℂ) • γ.matrix =
      (f : ℂ) • (1 : Matrix D D ℂ) - T.map 1) (α : ℝ≥0) :
    Scalar.log2 d ≤ renyiBits α γ := by
  refine log_le_renyiBits_of_cap α γ (Nat.cast_pos.mpr hd) (fun i => ?_)
  have hsize : (f : ℝ) * d ≤ ((Fintype.card D * f - Fintype.card ι : ℕ) : ℝ) := by
    exact_mod_cast complement_size hd hD hf
  have h := (mul_le_mul_of_nonneg_right hsize (γ.weights_nonneg i)).trans
    (complement_weight T γ hγ i)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hd), mul_comm]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hf' : (0 : ℝ) < f)
  rwa [← mul_assoc, mul_one]

end Delayed.Proof

end

section

/- Delayed.Proof.EmbeddedInputs -/
/-!
# Embedding an input subspace at every block length

If a channel simulates another after preprocessing its input, the same
identity holds on tensor powers. Matrix units span the full joint matrix
space, so this includes inputs entangled across uses.
-/

open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped Matrix

namespace Delayed.Proof

variable {ι B D ξ κ : Type} [Fintype ι] [DecidableEq ι] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D] [Fintype ξ] [Fintype κ]

/-- An identity of channel maps after input preprocessing lifts to every tensor power. -/
theorem precompose_power_map {η : Type} [Fintype η] (A : KrausChannel B D ξ)
    (E : KrausChannel ι D κ) (I : KrausChannel ι B η)
    (h : ∀ X, A.map (I.map X) = E.map X) (j : ℕ)
    (X : Matrix (PositiveTensorIndex ι j) (PositiveTensorIndex ι j) ℂ) :
    (positiveTensorPower A j).map ((positiveTensorPower I j).map X) =
      (positiveTensorPower E j).map X := by
  induction j with
  | zero => exact h X
  | succ j ih =>
    change Matrix (PositiveTensorIndex ι j × ι) (PositiveTensorIndex ι j × ι) ℂ at X
    change ((positiveTensorPower A j).tensor A).map
      (((positiveTensorPower I j).tensor I).map X) =
        ((positiveTensorPower E j).tensor E).map X
    induction X using Matrix.induction_on' with
    | h_zero => simp
    | h_add X Y hX hY => simp only [KrausChannel.map_add, hX, hY]
    | h_std_basis x y c =>
      obtain ⟨x, u⟩ := x
      obtain ⟨y, v⟩ := y
      rw [← mul_one c, ← Matrix.single_kronecker_single, tensor_map, tensor_map,
        tensor_map, ih, h]

/-- Each joint output of the original channel is attainable by embedding its input. -/
theorem embedded_power_output (A : KrausChannel B D ξ) (E : KrausChannel ι D κ)
    (J : Matrix B ι ℂ) (hj : Jᴴ * J = 1) (he : ∀ X, A.map (J * X * Jᴴ) = E.map X)
    (j : ℕ) (ρ : DensityMatrix (PositiveTensorIndex ι j)) :
    ∃ σ, (positiveTensorPower A j).output σ = (positiveTensorPower E j).output ρ := by
  let I := isometryChannel J hj
  have h (X : Matrix ι ι ℂ) : A.map (I.map X) = E.map X := by
    have hI : I.map X = J * X * Jᴴ := by simp [I, isometryChannel, KrausChannel.map]
    rw [hI, he]
  refine ⟨(positiveTensorPower I j).output ρ, ?_⟩
  apply DensityMatrix.ext
  exact precompose_power_map A E I h j ρ.matrix

end Delayed.Proof

end

section

/- Delayed.Proof.ResetPower -/
/-!
# Discarding the complementary branch

For a lower bound it suffices to compare the reset state with one
attainable output at the order in question. The comparison remains
valid in the presence of any other channel and hence at every length.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped Matrix NNReal

namespace Delayed.Proof

variable {B D ξ ι κ C : Type} [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
  [Fintype ξ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype C] [DecidableEq C]

variable (A : KrausChannel B D ξ) (E : KrausChannel ι D κ) (e : ι ⊕ C ≃ B) (γ : DensityMatrix D)
  (hA : ∀ X, A.map X = E.map (X.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) +
    (X.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).trace • γ.matrix)
include hA

omit [DecidableEq C] in
theorem averaged_compression (X : Matrix B B ℂ) :
    let J := (1 : Matrix B B ℂ).submatrix id (e ∘ Sum.inl)
    let K := (1 : Matrix B B ℂ).submatrix id (e ∘ Sum.inr)
    A.map X = E.map (Jᴴ * X * J) + (Kᴴ * X * K).trace • γ.matrix := by
  dsimp only
  rw [compress_matrix (e ∘ Sum.inl), compress_matrix (e ∘ Sum.inr), hA]

theorem reset_power_bound_iff [Nonempty B] [Nonempty ι] [Nonempty C]
    (α : ℝ≥0) (hγ : ∃ σ, renyiBits α (E.output σ) ≤ renyiBits α γ)
    (j : ℕ) (s : ℝ) :
    (∀ ρ, s ≤ renyiBits α ((positiveTensorPower A j).output ρ)) ↔
    (∀ ρ, s ≤ renyiBits α ((positiveTensorPower E j).output ρ)) := by
  let J := (1 : Matrix B B ℂ).submatrix id (e ∘ Sum.inl)
  let K := (1 : Matrix B B ℂ).submatrix id (e ∘ Sum.inr)
  obtain ⟨hj, hk, ho, _⟩ := complement_coordinates e
  obtain ⟨R, hR⟩ := exists_reset_channel C γ
  have h (X : Matrix B B ℂ) : A.map X = E.map (Jᴴ * X * J) + R.map (Kᴴ * X * K) := by
    rw [hR]
    exact averaged_compression A E e γ hA X
  refine parallel_replace A E α s ?_ j
  intro μ ν ζ _ _ _ _ _ _ H
  refine (branch_tensor_bound_iff A E R J K hj hk ho h H α s).trans ?_
  exact ⟨And.left, fun he => ⟨he, reset_tensor_bound E R γ hR H hγ he⟩⟩

end Delayed.Proof

end

section

/- Delayed.Proof.DataExtension -/
/-!
# A rectangular data channel with extra input coordinates

Padding preserves the entropy of each attainable output. The extra
inputs preserve every lower bound, even for joint inputs. The same
channel works for every order, including order zero.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal Matrix

namespace Delayed.Proof

variable {ι ο D κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype D] [DecidableEq D] [Fintype κ]

theorem averaged_recover {B C ξ : Type} [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype ξ]
    (A : KrausChannel B D ξ) (E : KrausChannel ι D κ) (e : ι ⊕ C ≃ B) (γ : DensityMatrix D)
    (hA : ∀ X, A.map X = E.map (X.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)) +
      (X.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).trace • γ.matrix)
    (j : ℕ) (ρ : DensityMatrix (PositiveTensorIndex ι j)) :
    ∃ σ, (positiveTensorPower A j).output σ = (positiveTensorPower E j).output ρ := by
  let J := (1 : Matrix B B ℂ).submatrix id (e ∘ Sum.inl)
  let K := (1 : Matrix B B ℂ).submatrix id (e ∘ Sum.inr)
  obtain ⟨hj, _, ho, _⟩ := complement_coordinates e
  refine embedded_power_output A E J hj (fun X => ?_) j ρ
  have hz : Kᴴ * J = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose ho
  have hm : A.map (J * X * Jᴴ) =
      E.map (Jᴴ * (J * X * Jᴴ) * J) + (Kᴴ * (J * X * Jᴴ) * K).trace • γ.matrix :=
    averaged_compression A E e γ hA _
  have hJ : Jᴴ * J = 1 := hj
  rw [hm, ← Matrix.mul_assoc Jᴴ, ← Matrix.mul_assoc Jᴴ, hJ, Matrix.one_mul,
    Matrix.mul_assoc, hJ, Matrix.mul_one, ← Matrix.mul_assoc Kᴴ, ← Matrix.mul_assoc Kᴴ,
    hz, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero, zero_smul, add_zero]

variable [Nonempty ι] [Nonempty ο] [Nonempty D]

theorem extend_data (T : KrausChannel ι ο κ) (F : Type) [Fintype F] [DecidableEq F] [Nonempty F]
    (u : ο ↪ D) (hd : 2 * Fintype.card ο ≤ Fintype.card D)
    (hf : Fintype.card ι * Fintype.card D ≤ Fintype.card F)
    (hT : ∀ i j a b, T.map (Matrix.single i j 1) a b ∈ rationalEntries) :
    ∃ (n : ℕ) (A : KrausChannel (F × D) D (Fin n)),
      mixedUnitary (prependFlat F A) ∧
      (∀ i j a b, A.map (Matrix.single i j 1) a b ∈ rationalEntries) ∧
      ∀ (j : ℕ) (α : ℝ≥0),
        (∀ ρ, ∃ σ, renyiBits α ((positiveTensorPower A j).output σ) =
          renyiBits α ((positiveTensorPower T j).output ρ)) ∧
        ∀ s : ℝ, (∀ ρ, s ≤ renyiBits α ((positiveTensorPower T j).output ρ)) →
          ∀ σ, s ≤ renyiBits α ((positiveTensorPower A j).output σ) := by
  let E := padOutput T u
  let c := Fintype.card D * Fintype.card F - Fintype.card ι
  have hc : 0 < c := (Nat.mul_pos Fintype.card_pos Fintype.card_pos).trans_le
    (complement_size Fintype.card_pos hd hf)
  haveI : NeZero c := ⟨hc.ne'⟩
  have hlt := Nat.lt_of_sub_pos hc
  let e : ι ⊕ Fin c ≃ F × D := Fintype.equivOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, mul_comm]
    exact Nat.add_sub_of_le hlt.le)
  obtain ⟨γ, hγ⟩ := exists_complement_state E hf hlt
  obtain ⟨n, A, hU, hA⟩ := exists_averaged_data E e hf γ (by rw [Fintype.card_fin]; exact hγ)
  have he := padOutput_rational T u hT
  refine ⟨n, A, hU, averaged_rational A E e γ hA he (complement_rational E γ he hc hγ), ?_⟩
  intro j α
  constructor
  · intro ρ
    obtain ⟨σ, hσ⟩ := averaged_recover A E e γ hA j ρ
    exact ⟨σ, (congrArg (renyiBits α) hσ).trans (renyi_padOutput_power T u j α ρ)⟩
  · intro s hs
    have hcomp : ∃ ρ, renyiBits α (E.output ρ) ≤ renyiBits α γ := by
      let ρ := maximallyMixed ι
      refine ⟨ρ, ?_⟩
      have heq : renyiBits α (E.output ρ) = renyiBits α (T.output ρ) :=
        renyi_padOutput_power T u 0 α ρ
      exact heq.le.trans ((renyiBits_le_dimension α _).trans
        (complement_entropy E γ Fintype.card_pos hd hf Fintype.card_pos hγ α))
    apply (reset_power_bound_iff A E e γ hA α hcomp j s).mpr
    exact fun ρ => (hs ρ).trans_eq (renyi_padOutput_power T u j α ρ).symm

end Delayed.Proof

end

section

/- Delayed.Proof.DataCode -/
/-!
# A numbered data extension

Use the given numbering on the original inputs and put the complementary
inputs last. This fixes the Choi table independently of all choices of
dilations used to prove mixed unitarity.
-/

set_option autoImplicit false
open Nonadditivity.Channels Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal
namespace Delayed.Proof

def dataCode (n o d f : ℕ) (c : QTable) : QTable :=
  averagedCode n d f (padTable n o d c)

theorem dataCode_rec {α : Type} [Primcodable α] {n o d f : α → ℕ} {c : α → QTable}
    (hn : Primrec n) (ho : Primrec o) (hd : Primrec d) (hf : Primrec f) (hc : Primrec c) :
    Primrec fun z => dataCode (n z) (o z) (d z) (f z) (c z) :=
  averagedCode_rec hn hd hf (padTable_rec hn ho hd hc)

theorem extend_data_table {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype ο] [DecidableEq ο] [Nonempty ο] [Fintype κ]
    {n o d f : ℕ} [NeZero d] [NeZero f]
    (T : KrausChannel ι ο κ) (I : ι ≃ Fin n) (O : ο ≃ Fin o)
    (c : QTable) (hT : BasisTable T I O c) (hd : 2*o ≤ d) (hf : n*d ≤ f) :
    ∃ (r : ℕ) (A : KrausChannel (Fin f × Fin d) (Fin d) (Fin r)),
      mixedUnitary (prependFlat (Fin f) A) ∧
      BasisTable A finProdFinEquiv (Equiv.refl _) (dataCode n o d f c) ∧
      ∀ (j : ℕ) (α : ℝ≥0),
        (∀ ρ, ∃ σ, renyiBits α ((positiveTensorPower A j).output σ) =
          renyiBits α ((positiveTensorPower T j).output ρ)) ∧
        ∀ s : ℝ, (∀ ρ, s ≤ renyiBits α ((positiveTensorPower T j).output ρ)) →
          ∀ σ, s ≤ renyiBits α ((positiveTensorPower A j).output σ) := by
  have hi : Fintype.card ι = n := (Fintype.card_congr I).trans (Fintype.card_fin _)
  have ho : Fintype.card ο = o := (Fintype.card_congr O).trans (Fintype.card_fin _)
  have hD : 2 * Fintype.card ο ≤ Fintype.card (Fin d) := by rwa [ho, Fintype.card_fin]
  have hF : Fintype.card ι * Fintype.card (Fin d) ≤ Fintype.card (Fin f) := by
    rwa [hi, Fintype.card_fin, Fintype.card_fin]
  have op : 0 < o := ho ▸ Fintype.card_pos
  have hp : 0 < d*f-n := (Nat.mul_pos (NeZero.pos f) op).trans_le (complement_size op hd hf)
  letI : NeZero (d*f-n) := ⟨hp.ne'⟩
  have lt := Nat.lt_of_sub_pos hp
  have hu : o ≤ d := by omega
  let u := basisInclusion O hu
  let E := padOutput T u
  let e := averagedIndex I d f lt.le
  obtain ⟨γ,hγ⟩ := exists_complement_state E hF (by simpa only [hi,Fintype.card_fin] using! lt)
  have hγ' : ((d*f-n : ℕ) : ℂ) • γ.matrix =
      (f : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - E.map 1 := by
    simpa only [hi,Fintype.card_fin] using! hγ
  obtain ⟨r,A,hU,hA⟩ := exists_averaged_data E e hF γ (by simpa only [Fintype.card_fin] using! hγ')
  refine ⟨r,A,hU,averagedCode_basis E I _ (hT.padOutput hu) γ lt hγ' A hA,?_⟩
  intro j α
  constructor
  · intro ρ
    obtain ⟨σ,hσ⟩ := averaged_recover A E e γ hA j ρ
    exact ⟨σ,(congrArg (renyiBits α) hσ).trans (renyi_padOutput_power T u j α ρ)⟩
  · intro s hs
    have hcomp : ∃ ρ, renyiBits α (E.output ρ) ≤ renyiBits α γ := by
      let ρ := maximallyMixed ι
      have eq : renyiBits α (E.output ρ) = renyiBits α (T.output ρ) :=
        renyi_padOutput_power T u 0 α ρ
      exact ⟨ρ,eq.le.trans ((renyiBits_le_dimension α _).trans
        (complement_entropy E γ Fintype.card_pos hD hF Fintype.card_pos hγ α))⟩
    apply (reset_power_bound_iff A E e γ hA α hcomp j s).mpr
    exact fun ρ => (hs ρ).trans_eq (renyi_padOutput_power T u j α ρ).symm

end Delayed.Proof

end

section

/- Delayed.Proof.FlatPower -/
/-!
# Uniform registers on all uses of a channel

Matrix units on a product are Kronecker products. Linearity therefore
gives the factorization for joint inputs with arbitrary correlations.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped Kronecker

namespace Delayed.Proof

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable (L : Type) [Fintype L] [DecidableEq L] [Nonempty L]

private theorem flat_power_entry (T : KrausChannel ι ο κ) (j : ℕ)
    (X : Matrix (PositiveTensorIndex ι j) (PositiveTensorIndex ι j) ℂ)
    (a b : PositiveTensorIndex L j) (i k : PositiveTensorIndex ο j) :
    (positiveTensorPower (prependFlat L T) j).map X
      ((zipSplit L ο j).symm (a, i)) ((zipSplit L ο j).symm (b, k)) =
    (maximallyMixed (PositiveTensorIndex L j)).matrix a b *
      (positiveTensorPower T j).map X i k := by
  induction j with
  | zero =>
    change (prependFlat L T).map X (a, i) (b, k) = _
    erw [prependFlat_map]
    rfl
  | succ j ih =>
    change ((positiveTensorPower (prependFlat L T) j).tensor (prependFlat L T)).map X
      ((zipSplit L ο j).symm (a.1, i.1), (a.2, i.2))
      ((zipSplit L ο j).symm (b.1, k.1), (b.2, k.2)) =
      (maximallyMixed (PositiveTensorIndex L j × L)).matrix a b *
        ((positiveTensorPower T j).tensor T).map X i k
    rw [← maximallyMixed_tensor_eq]
    change Matrix (PositiveTensorIndex ι j × ι) (PositiveTensorIndex ι j × ι) ℂ at X
    induction X using Matrix.induction_on' with
    | h_zero => simp; exact Or.inr rfl
    | h_add X Y hX hY =>
      simp only [KrausChannel.map_add, Matrix.add_apply, hX, hY]
      rw [← mul_add]
      rfl
    | h_std_basis x y c =>
      obtain ⟨x, u⟩ := x
      obtain ⟨y, v⟩ := y
      rw [← mul_one c, ← Matrix.single_kronecker_single, tensor_map, tensor_map, prependFlat_map]
      simp only [DensityMatrix.tensor, Matrix.kroneckerMap_apply, ih]
      exact mul_mul_mul_comm _ _ _ _

theorem prependFlat_power_output (T : KrausChannel ι ο κ) (j : ℕ)
    (ρ : DensityMatrix (PositiveTensorIndex ι j)) :
    ((positiveTensorPower (prependFlat L T) j).output ρ).reindex (zipSplit L ο j) =
      (maximallyMixed (PositiveTensorIndex L j)).tensor ((positiveTensorPower T j).output ρ) := by
  apply DensityMatrix.ext
  apply Matrix.ext
  rintro ⟨a, i⟩ ⟨b, k⟩
  exact flat_power_entry L T j ρ.matrix a b i k

end Delayed.Proof

end

section

/- Delayed.Proof.FlatEntropy -/
/-!
# The uniform entropy contribution

Appending a uniform register shifts the entropy of each output by the same
amount per use, including at the order-zero and order-one endpoints.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.Entropy Nonadditivity.RegularizedHolevo
open scoped NNReal Kronecker

namespace Delayed.Proof

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]
variable (L : Type) [Fintype L] [DecidableEq L] [Nonempty L]

theorem renyi_prependFlat_power (T : KrausChannel ι ο κ) (j : ℕ)
    (ρ : DensityMatrix (PositiveTensorIndex ι j)) (α : ℝ≥0) :
    renyiBits α ((positiveTensorPower (prependFlat L T) j).output ρ) =
      ((j + 1 : ℕ) : ℝ) * Scalar.log2 (Fintype.card L) +
      renyiBits α ((positiveTensorPower T j).output ρ) := by
  rw [← renyiBits_reindex _ _ (zipSplit L ο j), prependFlat_power_output, renyiBits_tensor,
    renyiBits_uniform, positiveTensorIndex_card, Nat.cast_pow, Scalar.log2, Real.log_pow,
    mul_div_assoc]
  rfl

theorem prependFlat_least (T : KrausChannel ι ο κ) (j : ℕ) {α : ℝ≥0} {t : ℝ}
    (h : IsLeast (renyiBits α '' (positiveTensorPower T j).outputs) (((j + 1 : ℕ) : ℝ) * t)) :
    IsLeast (renyiBits α '' (positiveTensorPower (prependFlat L T) j).outputs)
      (((j + 1 : ℕ) : ℝ) * (Scalar.log2 (Fintype.card L) + t)) := by
  rw [mul_add]
  constructor
  · obtain ⟨_, ⟨ρ, rfl⟩, hρ⟩ := h.1
    refine ⟨_, ⟨ρ, rfl⟩, ?_⟩
    rw [renyi_prependFlat_power, hρ]
  · rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
    rw [renyi_prependFlat_power]
    exact add_le_add le_rfl (h.2 ⟨_, ⟨ρ, rfl⟩, rfl⟩)

theorem prependFlat_strict (T : KrausChannel ι ο κ) (j : ℕ) {α : ℝ≥0} {t g : ℝ}
    (h : ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) < ((j + 1 : ℕ) : ℝ) * (t - g)) :
    ∃ ρ, renyiBits α ((positiveTensorPower (prependFlat L T) j).output ρ) <
      ((j + 1 : ℕ) : ℝ) * (Scalar.log2 (Fintype.card L) + t - g) := by
  obtain ⟨ρ, hρ⟩ := h
  refine ⟨ρ, ?_⟩
  rw [renyi_prependFlat_power, add_sub_assoc, mul_add]
  exact add_lt_add_right hρ _

end Delayed.Proof

end

section

/- Delayed.Proof.FlatHolevo -/
/-!
# An entropy shift common to all inputs cancels in the Holevo quantity

Use the same input ensemble for both channels. This avoids any assumed
invariance of the optimizer, including when the output dimensions differ.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.StateEnsembles
open Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.RegularizedHolevo

namespace Delayed.Proof

variable {ι ο κ ν η : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype κ] [Fintype ν] [DecidableEq ν] [Fintype η]

private theorem channel_average (S : KrausChannel ι ο κ) {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ρ : Fin n → DensityMatrix ι) :
    DensityMatrix.mixture p hp hs (fun i => S.output (ρ i)) =
      S.output (DensityMatrix.mixture p hp hs ρ) := by
  apply DensityMatrix.ext
  change (∑ i, (p i : ℂ) • S.linearMap (ρ i).matrix) =
    S.linearMap (∑ i, (p i : ℂ) • (ρ i).matrix)
  simp only [map_sum, _root_.map_smul]

variable [Nonempty ι] [Nonempty ο] [Nonempty ν]

omit [Nonempty ο] in
private theorem holevo_le_of_shift (S : KrausChannel ι ο κ) (T : KrausChannel ι ν η)
    (c : ℝ) (h : ∀ ρ, (S.output ρ).vonNeumann = c + (T.output ρ).vonNeumann) :
    S.holevo ≤ T.holevo := by
  obtain ⟨ω, hω⟩ := S.outputs_nonempty
  refine csSup_le ⟨_, ⟨StateEnsembles.singleton ω hω, rfl⟩⟩ ?_
  rintro _ ⟨e, rfl⟩
  have he : ∀ i, ∃ ρ, S.output ρ = e.state i := e.state_mem
  choose ρ hρ using he
  let f : Ensemble T.outputs := ⟨e.size, e.weight, e.weight_nonneg, e.weight_sum,
    fun i => T.output (ρ i), fun i => ⟨ρ i, rfl⟩⟩
  refine le_trans (b := f.information) ?_ (le_csSup (information_bddAbove T.outputs) ⟨f, rfl⟩)
  have hs : e.state = fun i => S.output (ρ i) := (funext hρ).symm
  simp only [Ensemble.information, Ensemble.average, f, hs, channel_average, h, mul_add,
    Finset.sum_add_distrib, ← Finset.sum_mul, e.weight_sum, one_mul, add_sub_add_left_eq_sub,
    le_refl]

theorem holevo_eq_of_shift (S : KrausChannel ι ο κ) (T : KrausChannel ι ν η)
    (c : ℝ) (h : ∀ ρ, (S.output ρ).vonNeumann = c + (T.output ρ).vonNeumann) :
    S.holevo = T.holevo := by
  refine le_antisymm (holevo_le_of_shift S T c h) (holevo_le_of_shift T S (-c) ?_)
  intro ρ
  rw [h, neg_add_cancel_left]

theorem flat_holevo (L : Type) [Fintype L] [DecidableEq L] [Nonempty L]
    (T : KrausChannel ι ο κ) (j : ℕ) :
    (positiveTensorPower (prependFlat L T) j).holevoBits =
      (positiveTensorPower T j).holevoBits := by
  unfold holevoBits
  congr 1
  apply holevo_eq_of_shift _ _ (Real.log (Fintype.card (PositiveTensorIndex L j)))
  intro ρ
  rw [← DensityMatrix.reindex_entropy _ (zipSplit L ο j), prependFlat_power_output,
    DensityMatrix.tensor_entropy, maximallyMixed_entropy]

end Delayed.Proof

end

section

/- Delayed.Proof.FlatMixed -/
/-!
# A mixed-unitary implementation of a measured label

First apply the channel to the data, then the coherent controlled unitary.
Depolarizing the label at the end discards its off-diagonal blocks.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped Matrix Kronecker

namespace Delayed.Proof

variable {ζ ι κ : Type} [Fintype ζ] [DecidableEq ζ] [Nonempty ζ]
  [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Nonempty ζ] in
private theorem control_diagonal (U : ζ → unitary (Matrix ι ι ℂ)) (z : ζ)
    (Y : Matrix (ζ × ι) (ζ × ι) ℂ) :
    selector z * (unitaryChannel (controlUnitary U)).map Y * (selector z)ᴴ =
      (U z : Matrix ι ι ℂ) * (selector z * Y * (selector z)ᴴ) * (U z : Matrix ι ι ℂ)ᴴ := by
  have h := congrArg Matrix.conjTranspose (selector_controlUnitary U z)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h
  rw [unitaryChannel_map, ← Matrix.mul_assoc, ← Matrix.mul_assoc, selector_controlUnitary]
  simp only [Matrix.mul_assoc, h]

theorem mixedUnitary_flat_extension {T : KrausChannel ι ι κ} (hT : mixedUnitary T)
    (U : ζ → unitary (Matrix ι ι ℂ)) :
    mixedUnitary (prependFlat ζ (T.covariantExtension U)) := by
  have hA : mixedUnitary (T.amplify ζ) := mixedUnitary_tensor mixedUnitary_identity hT
  have hB := mixedUnitary_comp (mixedUnitary_unitaryChannel (controlUnitary U)) hA
  have h := mixedUnitary_comp
    (mixedUnitary_tensor (mixedUnitary_depolarize ζ) mixedUnitary_identity) hB
  obtain ⟨m, p, hp, hs, V, hV⟩ := h
  refine ⟨m, p, hp, hs, V, ?_⟩
  rw [← hV]
  funext X
  rw [prependFlat_map, covariantExtension, controlled_map, KrausChannel.comp_map,
    reset_first_map _ depolarize_map, KrausChannel.comp_map]
  simp only [control_diagonal, selector_amplify, outputUnitary_map]

end Delayed.Proof

end

section

/- Delayed.Proof.RelabelPower -/
/-!
# Passing from product registers to a single finite index

Relabeling the Kraus family at the same time allows the final witnesses
to use initial segments for the input, output and environment.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

def powerEquiv {ι μ : Type} (e : ι ≃ μ) : (j : ℕ) →
    PositiveTensorIndex ι j ≃ PositiveTensorIndex μ j
  | 0 => e
  | j + 1 => (powerEquiv e j).prodCongr e

variable {ι μ κ η : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]
  [Fintype κ] [Fintype η]

theorem power_relabel (T : KrausChannel ι ι κ) (e : ι ≃ μ) (f : κ ≃ η) (j : ℕ) :
    positiveTensorPower ((T.reindex e e).reindexKraus f) j =
      ((positiveTensorPower T j).reindex (powerEquiv e j) (powerEquiv e j)).reindexKraus
        (powerEquiv f j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [positiveTensorPower, ih]
    apply KrausChannel.ext
    funext k
    apply Matrix.ext
    intro i l
    rfl

theorem relabel_output (T : KrausChannel ι ι κ) (e : ι ≃ μ) (f : κ ≃ η)
    (ρ : DensityMatrix ι) :
    ((T.reindex e e).reindexKraus f).output (ρ.reindex e) = (T.output ρ).reindex e := by
  apply DensityMatrix.ext
  rw [output_matrix, reindexKraus_map]
  exact T.reindex_map e e ρ.matrix

theorem relabel_entropy_values (T : KrausChannel ι ι κ) (e : ι ≃ μ) (f : κ ≃ η)
    (j : ℕ) (α : ℝ≥0) :
    renyiBits α '' (positiveTensorPower ((T.reindex e e).reindexKraus f) j).outputs =
      renyiBits α '' (positiveTensorPower T j).outputs := by
  rw [power_relabel]
  ext s
  constructor
  · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
    refine ⟨_, ⟨ρ.reindex (powerEquiv e j).symm, rfl⟩, ?_⟩
    rw [← renyiBits_reindex α _ (powerEquiv e j), ← relabel_output _ _ (powerEquiv f j)]
    have he : (ρ.reindex (powerEquiv e j).symm).reindex (powerEquiv e j) = ρ :=
      Nonadditivity.StateEnsembles.density_reindex_symm ρ (powerEquiv e j).symm
    rw [he]
  · rintro ⟨_, ⟨ρ, rfl⟩, rfl⟩
    refine ⟨_, ⟨ρ.reindex (powerEquiv e j), rfl⟩, ?_⟩
    rw [relabel_output, renyiBits_reindex]

theorem relabel_rate [Nonempty ι] [Nonempty μ] (T : KrausChannel ι ι κ)
    (e : ι ≃ μ) (f : κ ≃ η) (j : ℕ) :
    normalizedPowerHolevo ((T.reindex e e).reindexKraus f) j = normalizedPowerHolevo T j := by
  rw [normalizedPowerHolevo, normalizedPowerHolevo, power_relabel,
    holevoBits_eq_of_map_eq _ _ (reindexKraus_map _ _), holevoBits_reindex]

theorem relabel_erasure [Nonempty ι] [Nonempty μ] (T : KrausChannel ι ι κ)
    (e : ι ≃ μ) (f : κ ≃ η) (h : ∀ ρ, T.output (T.output ρ) = maximallyMixed ι)
    (σ : DensityMatrix μ) :
    let S := (T.reindex e e).reindexKraus f
    S.output (S.output σ) = maximallyMixed μ := by
  have hσ : (σ.reindex e.symm).reindex e = σ := by
    exact Nonadditivity.StateEnsembles.density_reindex_symm σ e.symm
  dsimp only
  rw [← hσ, relabel_output, relabel_output, h]
  apply DensityMatrix.ext
  ext i j : 1
  simp [DensityMatrix.reindex, maximallyMixed, Fintype.card_congr e, Matrix.reindex_apply,
    Matrix.one_apply]

end Delayed.Proof

end


