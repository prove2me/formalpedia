-- Prove2me | Definitions.hex_44.hex_7d.Def_NCSharing03
-- name    : NCSharing03
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:15:18.185086+00:00
-- url     : https://prove2.me/theorems/447da377-51ec-5aa5-b900-bc4b69299e61
-- title:
--   Block inputs and the marginal states of the shares
-- statement:
--   The sharing encoder distributes tensor factors among the receivers and the environment. The calculation of the marginal states holds for arbitrary block inputs. It tracks the classical flags and the quantum registers needed to bound conditional output entropy.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.SharingFlags, Noncomputability.SharingProduct, Noncomputability.Size, Noncomputability.SharingProblem.

import Definitions.hex_fe.hex_b4.Def_NCSharing02
import Definitions.hex_e2.hex_6b.Def_NCModel
import Mathlib.Data.Matrix.Basis

/- Noncomputability.SharingFlags -/
section
/-!
# Public flags for the lower bound

For any finite real probability law, both outputs receive orthogonal
copies of the flag. On the test input for the lower bound each marginal
is identical in every branch. Thus the two flagged states are tensor
products with the same classical flag, and its entropy cancels.
-/

namespace Noncomputability.Sharing

open Nonadditivity Entropy Channels
open scoped Kronecker ComplexOrder
noncomputable section

/-- A finite probability law, including laws with zero or unequal weights. -/
structure FlagLaw (F : Type) [Fintype F] where
  weight : F → ℝ
  nonneg : ∀ f, 0 ≤ weight f
  sum_one : ∑ f, weight f = 1

variable {F : Type} [Fintype F] [DecidableEq F] (p : FlagLaw F)

omit [DecidableEq F] in
include p in
theorem FlagLaw.nonempty : Nonempty F := by
  by_contra h
  haveI : IsEmpty F := not_nonempty_iff.mp h
  have hs := p.sum_one
  simp at hs

def FlagLaw.state : DensityMatrix F where
  matrix := Matrix.diagonal (fun f => (p.weight f : ℂ))
  positive := Matrix.PosSemidef.diagonal (fun f => by
    change (0 : ℂ) ≤ (p.weight f : ℂ)
    exact_mod_cast p.nonneg f)
  normalized := by
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, p.sum_one, Complex.ofReal_one]

section Flags
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
  (T : F → KrausChannel I B E)

/-- Insert a fixed orthogonal flag into the receiver's output. -/
private def tag (f : F) (A : Matrix B I ℂ) : Matrix (F × B) I ℂ :=
  fun y i => if y.1 = f then A y.2 i else 0

omit [Fintype I] [DecidableEq I] in
private theorem tag_gram (f : F) (A : Matrix B I ℂ) :
    (tag f A).conjTranspose * tag f A = A.conjTranspose * A := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem f (Finset.mem_univ f)]
  · simp [tag, Matrix.mul_apply]
  · intro g _ h
    simp [tag, h]

omit [DecidableEq I] [Fintype I] in
private theorem tagged_weight (f : F) (A : Matrix B I ℂ) :
    ((Real.sqrt (p.weight f) : ℂ) • tag f A).conjTranspose *
      ((Real.sqrt (p.weight f) : ℂ) • tag f A) =
    (p.weight f : ℂ) • (A.conjTranspose * A) := by
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, tag_gram]
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (p.nonneg f)]

/-- The public random branch with identical receiver and environment flags. -/
def flagged : KrausChannel I (F × B) (F × E) where
  kraus z := (Real.sqrt (p.weight z.1) : ℂ) • tag z.1 ((T z.1).kraus z.2)
  complete := by
    rw [Fintype.sum_prod_type]
    simp only [tagged_weight, ← Finset.smul_sum, KrausChannel.complete]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, p.sum_one, Complex.ofReal_one, one_smul]

omit [DecidableEq I] [Fintype B] in
private theorem tag_entry (f g h : F) (A : Matrix B I ℂ) (X : Matrix I I ℂ) (b c : B) :
    (((Real.sqrt (p.weight h) : ℂ) • tag h A) * X *
      ((Real.sqrt (p.weight h) : ℂ) • tag h A).conjTranspose) (f,b) (g,c) =
    if f = h then if g = h then
      (p.weight h : ℂ) * (A * X * A.conjTranspose) b c else 0 else 0 := by
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hw : star (Real.sqrt (p.weight h) : ℂ) * (Real.sqrt (p.weight h) : ℂ) =
      (p.weight h : ℂ) := by simp [← Complex.ofReal_mul, Real.mul_self_sqrt (p.nonneg h)]
  rw [hw]
  by_cases hf : f = h <;> by_cases hg : g = h <;>
    simp [tag, Matrix.mul_apply, hf, hg]

theorem flagged_kraus (f g : F) (e : E) (b : B) (i : I) :
    (flagged p T).kraus (f,e) (g,b) i =
      if g = f then (Real.sqrt (p.weight f) : ℂ) * (T f).kraus e b i else 0 := by
  by_cases h : g = f <;> simp [flagged, tag, h]

theorem flagged_entry (X : Matrix I I ℂ) (f g : F) (b c : B) :
    (flagged p T).map X (f,b) (g,c) =
      if f = g then (p.weight f : ℂ) * (T f).map X b c else 0 := by
  rw [KrausChannel.map, Matrix.sum_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem f (Finset.mem_univ f)]
  · by_cases h : f = g
    · subst g
      simp only [flagged, tag_entry, if_true, KrausChannel.map, Matrix.sum_apply, Finset.mul_sum]
    · simp only [flagged, tag_entry, if_true, if_neg h, if_neg (Ne.symm h), Finset.sum_const_zero]
  · intro t _ h
    simp only [flagged, tag_entry, if_neg (Ne.symm h), Finset.sum_const_zero]

private theorem kraus_ext (V W : KrausChannel I B E) (h : V.kraus = W.kraus) : V = W := by
  cases V
  cases W
  congr

theorem flagged_complementary :
    (flagged p T).complementary = flagged p (fun f => (T f).complementary) := by
  apply kraus_ext
  funext ⟨f,b⟩
  ext ⟨g,e⟩ i
  by_cases h : f = g
  · subst g
    rfl
  · simp [KrausChannel.complementary, flagged, tag, h, Ne.symm h]

theorem flagged_output [DecidableEq B] (ρ : DensityMatrix I) (σ : DensityMatrix B)
    (h : ∀ f, (T f).output ρ = σ) :
    (flagged p T).output ρ = p.state.tensor σ := by
  apply DensityMatrix.ext
  ext ⟨f,b⟩ ⟨g,c⟩
  rw [KrausChannel.output_matrix, flagged_entry, DensityMatrix.tensor_matrix,
    Matrix.kroneckerMap_apply]
  by_cases hfg : f = g
  · subst g
    simp [FlagLaw.state, ← h f]
  · simp [FlagLaw.state, hfg]

theorem coherent_flagged [DecidableEq B] [DecidableEq E]
    (ρ : DensityMatrix I) (σ : DensityMatrix B) (τ : DensityMatrix E)
    (h : ∀ f, (T f).output ρ = σ) (hc : ∀ f, (T f).complementary.output ρ = τ) :
    Channel.coherent (flagged p T) ρ = σ.vonNeumann - τ.vonNeumann := by
  rw [Channel.coherent, flagged_output p T ρ σ h, flagged_complementary,
    flagged_output p _ ρ τ hc, DensityMatrix.tensor_entropy, DensityMatrix.tensor_entropy,
    add_sub_add_left_eq_sub]

end Flags

section Sharing

variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype K] {b n L : ℕ} (T : KrausChannel I E K) (e : K ↪ Words b n)
  (j : F → Fin n → Fin (2*L+1)) (U : F → unitary (Matrix (Keys b n L) (Keys b n L) ℂ))

/-- The flagged encoder of a padded block with any joint law of omissions and unitaries. -/
def sharing : KrausChannel (I × Keys b n L) (F × Keys b n L) (F × E × Words b n) :=
  flagged p (fun f => receiver (padEnvironment T e) (j f) (U f))

omit [DecidableEq E] in
theorem sharing_kraus (f g : F) (a : E) (x : Words b n) (y : Keys b n L)
    (i : I) (k : Keys b n L) :
    (sharing p T e j U).kraus (f,a,x) (g,y) (i,k) =
      if g = f then (Real.sqrt (p.weight f) : ℂ) *
        ((padEnvironment T e).kraus ((block b (j f)).symm (x,y)).1 a i *
          (U f).val ((block b (j f)).symm (x,y)).2 k) else 0 := by
  rw [sharing, flagged_kraus]
  rfl

theorem sharing_coherent (ρ : DensityMatrix I) (hL : 0 < L) :
    Channel.coherent (sharing p T e j U) (ρ.tensor (maximallyMixed (Keys b n L))) =
      (n : ℝ) * (2 * L - 1 : ℝ) * b * Real.log 2 - (T.output ρ).vonNeumann := by
  have hout : (padEnvironment T e).output ρ = T.output ρ :=
    DensityMatrix.ext (padEnvironment_map T e ρ.matrix)
  unfold sharing
  rw [coherent_flagged p _ _ (maximallyMixed (Keys b n L))
    (((padEnvironment T e).output ρ).tensor (maximallyMixed (Words b n)))
    (fun f => receiver_output _ (j f) (U f) ρ)
    (fun f => environment_output _ (j f) (U f) ρ hL), hout,
    DensityMatrix.tensor_entropy, maximallyMixed_entropy, maximallyMixed_entropy]
  simp only [Keys, Words, Key, Word, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The coherent-information lower bound for any finite flag distribution.
All entropies are in nats, before normalization by the block length. -/
theorem sharing_lower [Nonempty I] (hL : 0 < L) :
    (n : ℝ) * (2 * L - 1 : ℝ) * b * Real.log 2 - T.minimumEntropy ≤
      Channel.quantumInfo (sharing p T e j U) := by
  haveI : Nonempty F := p.nonempty
  apply sub_le_comm.mp
  apply le_csInf (T.outputs_nonempty.image _)
  rintro _ ⟨_, ⟨ρ, rfl⟩, rfl⟩
  apply sub_le_comm.mp
  rw [← sharing_coherent p T e j U ρ hL]
  exact Channel.coherent_le_quantumInfo _ _

end Sharing
end
end Noncomputability.Sharing
end

/- Noncomputability.SharingProduct -/
section
/-!
# Products of sharing channels

Concatenating the two strings of omitted coordinates, multiplying their
probabilities, and using the tensor product of the key unitaries yields
the ordinary tensor product of channels. We compare all three Kraus
indices, so the complementary channel is transported as well.
-/

namespace Noncomputability.Sharing

open Nonadditivity Entropy Channels RegularizedHolevo
open scoped Matrix Kronecker
noncomputable section

variable {m n b L : ℕ}

/-- Concatenate coordinate strings, gathering the two data systems first. -/
private def gather {A B C D X Y : Type} (e : A × C ≃ X) (d : B × D ≃ Y) :
    (A × B) × (C × D) ≃ X × Y :=
  (Equiv.prodProdProdComm A B C D).trans (e.prodCongr d)

private theorem block_append (j : Fin m → Fin (2*L+1)) (j' : Fin n → Fin (2*L+1))
    (x : Words b m) (y : Words b n) (k : Keys b m L) (l : Keys b n L) :
    (block b (Fin.append j j')).symm (Fin.append x y, Fin.append k l) =
    (Fin.append ((block b j).symm (x,k)).1 ((block b j').symm (y,l)).1,
     Fin.append ((block b j).symm (x,k)).2 ((block b j').symm (y,l)).2) := by
  apply Prod.ext
  · funext t
    change ((branch b (Fin.append j j' t)).symm (Fin.append x y t, Fin.append k l t)).1 = _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t
    · simp only [Fin.append_left]; rfl
    · simp only [Fin.append_right]; rfl
  · funext t
    change ((branch b (Fin.append j j' t)).symm (Fin.append x y t, Fin.append k l t)).2 = _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t
    · simp only [Fin.append_left]; rfl
    · simp only [Fin.append_right]; rfl

private def unitaryReindex {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ≃ B) (U : unitary (Matrix A A ℂ)) :
    unitary (Matrix B B ℂ) :=
  ⟨U.val.submatrix e.symm e.symm, by
    rw [Unitary.mem_iff]
    have h := Unitary.mem_iff.mp U.property
    simp only [Matrix.star_eq_conjTranspose] at h ⊢
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, h.1, h.2, Matrix.submatrix_one_equiv]
    exact ⟨rfl,rfl⟩⟩

abbrev KeyUnitary (b n L : ℕ) := unitary (Matrix (Keys b n L) (Keys b n L) ℂ)

def appendUnitary (U : KeyUnitary b m L) (V : KeyUnitary b n L) : KeyUnitary b (m+n) L :=
  unitaryReindex (Fin.appendEquiv m n) (tensorUnitary U V)

theorem appendUnitary_apply (U : KeyUnitary b m L) (V : KeyUnitary b n L)
    (x k : Keys b m L) (y l : Keys b n L) :
    (appendUnitary U V).val (Fin.append x y) (Fin.append k l) = U.val x k * V.val y l := by
  let e := Fin.appendEquiv (α := Key b L) m n
  change (tensorUnitary U V).val (e.symm (e (x,y))) (e.symm (e (k,l))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

variable {F G : Type} [Fintype F] [Fintype G]

def FlagLaw.prod (p : FlagLaw F) (q : FlagLaw G) : FlagLaw (F × G) where
  weight z := p.weight z.1 * q.weight z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, q.sum_one, mul_one, p.sum_one]

variable {K K' : Type} (e : K ↪ Words b m) (e' : K' ↪ Words b n)

def appendEmbedding : K × K' ↪ Words b (m+n) :=
  (e.prodMap e').trans (Fin.appendEquiv m n).toEmbedding

private theorem appendEmbedding_mem (x : Words b m) (y : Words b n) :
    Fin.append x y ∈ Set.range (appendEmbedding e e') ↔
      x ∈ Set.range e ∧ y ∈ Set.range e' := by
  constructor
  · rintro ⟨⟨k,l⟩, h⟩
    have ht : (e k, e' l) = (x,y) := (Fin.appendEquiv m n).injective h
    exact ⟨⟨k, congrArg Prod.fst ht⟩, ⟨l, congrArg Prod.snd ht⟩⟩
  · rintro ⟨⟨k,rfl⟩, ⟨l,rfl⟩⟩
    exact ⟨(k,l), rfl⟩

variable {I E I' E' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [Fintype E] [Fintype E'] [Fintype K] [Fintype K'] (T : KrausChannel I E K)
  (T' : KrausChannel I' E' K')

private theorem pad_outside (x : Words b m) (hx : x ∉ Set.range e) :
    (padEnvironment T e).kraus x = 0 :=
  Function.extend_apply' _ _ _ hx

private theorem pad_append [DecidableEq E] [DecidableEq E'] (x : Words b m) (y : Words b n)
    (a : E) (a' : E') (i : I) (i' : I') :
    (padEnvironment (T.tensor T') (appendEmbedding e e')).kraus (Fin.append x y) (a,a') (i,i') =
      (padEnvironment T e).kraus x a i * (padEnvironment T' e').kraus y a' i' := by
  by_cases h : x ∈ Set.range e ∧ y ∈ Set.range e'
  · rcases h with ⟨⟨k,rfl⟩,⟨l,rfl⟩⟩
    change (padEnvironment (T.tensor T') (appendEmbedding e e')).kraus
      (appendEmbedding e e' (k,l)) (a,a') (i,i') = _
    simp only [padEnvironment, e.injective.extend_apply, e'.injective.extend_apply,
      (appendEmbedding e e').injective.extend_apply]
    rfl
  · rw [pad_outside _ _ _ (mt (appendEmbedding_mem e e' x y).mp h)]
    by_cases hx : x ∈ Set.range e
    · rw [pad_outside _ _ _ (fun hy => h ⟨hx,hy⟩)]
      simp
    · rw [pad_outside _ _ _ hx]
      simp

/-- Finite choices defining a sharing implementation on a block. -/
structure Recipe (b n L : ℕ) (F K : Type) [Fintype F] where
  law : FlagLaw F
  embed : K ↪ Words b n
  omitAt : F → Fin n → Fin (2*L+1)
  unitaryAt : F → KeyUnitary b n L

namespace Recipe

-- Tensoring the data, key and flag bases produces nested finite function spaces.
set_option synthInstance.maxSize 2048

def prod (s : Recipe b m L F K) (t : Recipe b n L G K') : Recipe b (m+n) L (F × G) (K × K') where
  law := s.law.prod t.law
  embed := appendEmbedding s.embed t.embed
  omitAt z := Fin.append (s.omitAt z.1) (t.omitAt z.2)
  unitaryAt z := appendUnitary (s.unitaryAt z.1) (t.unitaryAt z.2)

variable [DecidableEq F] [DecidableEq G] [DecidableEq E] [DecidableEq E']

def channel (s : Recipe b m L F K) (T : KrausChannel I E K) :=
  sharing s.law T s.embed s.omitAt s.unitaryAt

set_option maxHeartbeats 700000 in
/-- Independent use of two sharing implementations amounts to concatenation,
up to a fixed permutation of the input, output and environment coordinates. -/
def tensor (s : Recipe b m L F K) (t : Recipe b n L G K')
    (T : KrausChannel I E K) (T' : KrausChannel I' E' K') :
    Channel.Relabel ((s.channel T).tensor (t.channel T')) ((s.prod t).channel (T.tensor T')) where
  input := gather (Equiv.refl _) (Fin.appendEquiv m n)
  output := gather (Equiv.refl _) (Fin.appendEquiv m n)
  env := gather (Equiv.refl _) (gather (Equiv.refl _) (Fin.appendEquiv m n))
  eq := by
    rintro ⟨⟨f,a,x⟩, ⟨f',a',x'⟩⟩ ⟨⟨g,y⟩,⟨g',y'⟩⟩ ⟨⟨i,k⟩,⟨i',k'⟩⟩
    change (s.channel T).kraus (f,a,x) (g,y) (i,k) *
        (t.channel T').kraus (f',a',x') (g',y') (i',k') =
      ((s.prod t).channel (T.tensor T')).kraus ((f,f'),(a,a'),Fin.append x x')
        ((g,g'),Fin.append y y') ((i,i'),Fin.append k k')
    unfold channel
    rw [sharing_kraus, sharing_kraus, sharing_kraus]
    by_cases h : g = f
    · subst g
      by_cases h' : g' = f'
      · subst g'
        simp only [if_true, prod, FlagLaw.prod, block_append, pad_append, appendUnitary_apply,
          Real.sqrt_mul (s.law.nonneg f), Complex.ofReal_mul]
        ring
      · simp [h']
    · simp [h]

/-- Index r means r+1 copies of the one-use recipe. -/
def power (s : Recipe b 1 L F K) :
    (r : ℕ) → Recipe b (r+1) L (PositiveTensorIndex F r) (PositiveTensorIndex K r)
  | 0 => s
  | r+1 => (power s r).prod s

private def refl {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype C]
    (M : KrausChannel A B C) : Channel.Relabel M M where
  input := Equiv.refl _
  output := Equiv.refl _
  env := Equiv.refl _
  eq _ _ _ := rfl

/-- A fixed channel used r+1 times is exactly the block construction. -/
def powerRelabel (s : Recipe b 1 L F K) (T : KrausChannel I E K) :
    (r : ℕ) → Channel.Relabel (positiveTensorPower (s.channel T) r)
      ((s.power r).channel (positiveTensorPower T r))
  | 0 => refl _
  | r+1 => ((powerRelabel s T r).tensor (refl _)).trans
      ((s.power r).tensor s (positiveTensorPower T r) T)

/-- The lower bound on every positive tensor power of one fixed flagged channel. -/
theorem lower [Nonempty I] (s : Recipe b 1 L F K) (T : KrausChannel I E K)
    (hL : 0 < L) (r : ℕ) :
    ((r+1 : ℕ) : ℝ) * (2 * L - 1 : ℝ) * b * Real.log 2 -
      (positiveTensorPower T r).minimumEntropy ≤
        Channel.quantumInfo (positiveTensorPower (s.channel T) r) := by
  haveI : Nonempty F := s.law.nonempty
  haveI : Nonempty (PositiveTensorIndex F r) := (s.power r).law.nonempty
  rw [(s.powerRelabel T r).quantum_eq]
  exact sharing_lower _ _ _ _ _ hL

/-- In the finite-channel convention of Section I, the one-use bases may
be flattened using any fixed choices of coordinates. -/
theorem q_lower (T M : Channel) (s : Recipe b 1 L F (Fin T.env))
    (d : Channel.Relabel M.kraus (s.channel T.kraus)) (hL : 0 < L) (r : ℕ) :
    (((2 * L - 1) * b : ℕ) : ℝ) - T.h r ≤ M.q r := by
  letI : NeZero T.input := ⟨T.input_pos.ne'⟩
  letI : NeZero M.input := ⟨M.input_pos.ne'⟩
  letI : NeZero M.output := ⟨M.output_pos.ne'⟩
  haveI : Nonempty F := s.law.nonempty
  have he : ∀ n, Nonempty (Channel.Relabel (positiveTensorPower M.kraus n)
      (positiveTensorPower (s.channel T.kraus) n)) := by
    intro n
    induction n with
    | zero => exact ⟨d⟩
    | succ n ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.tensor d⟩
  obtain ⟨e⟩ := he r
  have hn : (0 : ℝ) < ((r+1 : ℕ) : ℝ) := by positivity
  have hl := div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (s.lower T.kraus hL r) Scalar.log_two_pos.le) hn.le
  rw [sub_div, sub_div, mul_div_cancel_right₀ _ Scalar.log_two_pos.ne',
    mul_assoc ((r+1 : ℕ) : ℝ), mul_comm ((r+1 : ℕ) : ℝ), mul_div_cancel_right₀ _ hn.ne'] at hl
  rw [Channel.q, e.quantum_eq, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2*L),
    Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  exact hl

theorem Q_lower (T M : Channel) (s : Recipe b 1 L F (Fin T.env))
    (d : Channel.Relabel M.kraus (s.channel T.kraus)) (hL : 0 < L) :
    (((2 * L - 1) * b : ℕ) : ℝ) - T.hInf ≤ M.Q := by
  apply sub_le_comm.mp
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨r,rfl⟩
  exact sub_le_comm.mp ((s.q_lower T M d hL r).trans (M.q_le_Q r))

end Recipe
end
end Noncomputability.Sharing
end

/- Noncomputability.Size -/
section
/-!
# Dimension budget of Section II

Let s be any natural number with 1 ≤ δ s. We use 2 + s (rb + 1)
in place of the smallest possible L. The estimates include both public
flags, with at most 16^k + 1 unitaries and 2L + 1 omitted indices.
-/

namespace Noncomputability.Sharing
open Nonadditivity

def count (s b r : ℕ) : ℕ := 2 + s * (r * b + 1)

def aux (s b r : ℕ) : ℕ := 2 * count s b r * (r * b)

def offset (s b r : ℕ) : ℕ := (2 * count s b r - 1) * (r * b)

theorem offset_computable (s : ℕ) (b : Stage → ℕ) (hb : Computable b) :
    Computable (fun t : Trial => offset s (b t.1) (copies t)) := by
  have prod := Primrec.nat_mul.to_comp.comp copies_computable (hb.comp Computable.fst)
  have hL := Primrec.nat_add.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Computable.const s) (Computable.succ.comp prod))
  exact Primrec.nat_mul.to_comp.comp (Primrec.nat_sub.to_comp.comp
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) hL) (Computable.const 1)) prod

theorem width (δ : ℝ) (s b : ℕ) (hd : 0 < δ) (hs : 1 ≤ δ * s)
    (T : Channel) (hb : Scalar.log2 T.output ≤ b) (r : ℕ) :
    Scalar.log2 (T.power r).output + 1 ≤ δ * count s b (r+1) := by
  have eq : Scalar.log2 (T.power r).output = ((r+1 : ℕ) : ℝ) * Scalar.log2 T.output := by
    change Scalar.log2 (↑(T.output^(r+1)) : ℝ) = _
    rw [Scalar.log2, Scalar.log2, Nat.cast_pow, Real.log_pow, mul_div_assoc]
  rw [eq]
  have hp := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (r+1))
  have ht := mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ ((r+1 : ℕ) : ℝ) * b + 1 by positivity)
  unfold count
  push_cast at hp ht ⊢
  linarith

/-- Logarithmic size of the larger dimension with explicit inputs,
receiver shares and support of the two flags. -/
theorem dim_bound (i r L k : ℕ) (M : Channel)
    (hi : M.input ≤ i^r * 2^k)
    (ho : M.output ≤ (16^k + 1) * (2*L+1) * 2^k) :
    M.dim ≤ 2^(i*r + 5*k + 2*L + 1) := by
  have dbl (n : ℕ) : n + 1 ≤ 2^n := Nat.lt_pow_self (by decide : 1 < (2 : ℕ))
  apply max_le
  · calc
      _ ≤ i^r * 2^k := hi
      _ ≤ (2^i)^r * 2^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        ((Nat.le_succ i).trans (dbl i)) r)
      _ = 2^(i*r+k) := by rw [pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · have unit : 16^k + 1 ≤ 2^(4*k+1) := by
      rw [pow_succ, pow_mul]
      change 16^k + 1 ≤ 16^k * 2
      have : 0 < 16^k := by positivity
      omega
    calc
      _ ≤ (16^k + 1) * (2*L+1) * 2^k := ho
      _ ≤ 2^(4*k+1) * 2^(2*L) * 2^k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul unit (dbl _))
      _ = 2^(4*k+1+2*L+k) := by simp only [pow_add, mul_assoc]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem quadratic (s b i r : ℕ) (hr : 1 ≤ r) :
    i*r + 5*aux s b r + 2*count s b r + 1 ≤
      (i + 10 * count s b 1 * b + 2 * count s b 1 + 1) * r^2 := by
  have hL : count s b r ≤ count s b 1 * r := by
    unfold count
    nlinarith [Nat.mul_le_mul_left s hr]
  have hL' := hL.trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) r))
  have hR := Nat.mul_le_mul_left i (Nat.le_self_pow (by decide : 2 ≠ 0) r)
  unfold aux
  nlinarith [Nat.mul_le_mul_right (r*b) hL, Nat.one_le_pow 2 r hr]

theorem size_growth (s b i : ℕ) (M : ℕ → Channel)
    (hi : ∀ r, (M r).input ≤ i^(r+1) * 2^(aux s b (r+1)))
    (ho : ∀ r, (M r).output ≤
      (16^(aux s b (r+1)) + 1) * (2*count s b (r+1)+1) * 2^(aux s b (r+1))) :
    ∃ K : ℝ, 0 < K ∧ ∀ r, logScale (M r).dim ≤ (K * ((r : ℝ) + 1)) ^ 2 := by
  let A := i + 10 * count s b 1 * b + 2 * count s b 1 + 1
  refine ⟨(A : ℝ) + 1, by positivity, fun r => ?_⟩
  have dim : (M r).dim ≤ 2^(A * (r+1)^2) :=
    (dim_bound i _ _ _ _ (hi r) (ho r)).trans
      (Nat.pow_le_pow_right (by decide) (quadratic s b i (r+1) (by omega)))
  have dp : 0 < (M r).dim := (M r).input_pos.trans_le (le_max_left _ _)
  have log2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ Real.log ((2 : ℝ)^(A * (r+1)^2)) :=
      Real.log_le_log (by exact_mod_cast dp) (by exact_mod_cast dim)
    _ = (A : ℝ) * (r+1 : ℝ)^2 * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
    _ ≤ (A : ℝ) * (r+1 : ℝ)^2 := mul_le_of_le_one_right (by positivity) log2
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) A]) (by positivity)


/-- Only the finite-block estimates and actual number of flag labels are
needed from the channel. This derives the effective offset, the width
condition, and the quadratic dimension estimate for all repetitions. -/
theorem sharing_of_sizes (N : Stage → Channel) (M : Trial → Channel)
    (desc : Described M) (δ : ℝ) (hd : 0 < δ) (s : ℕ) (hs : 1 ≤ δ * s)
    (b : Stage → ℕ) (hb : Computable b) (out : ∀ i, Scalar.log2 (N i).output ≤ b i)
    (hi : ∀ t, (M t).input ≤ (N t.1).input ^ copies t * 2 ^ aux s (b t.1) (copies t))
    (ho : ∀ t, (M t).output ≤ (16 ^ aux s (b t.1) (copies t) + 1) *
      (2 * count s (b t.1) (copies t) + 1) * 2 ^ aux s (b t.1) (copies t))
    (hq : ∀ t n, (offset s (b t.1) (copies t) : ℝ) - ((N t.1).power t.2).h n ≤ (M t).q n)
    (hc : ∀ t n, (M t).c n ≤ (offset s (b t.1) (copies t) : ℝ) -
      ((N t.1).power t.2).h n +
      (((N t.1).power t.2).h n + 1) / count s (b t.1) (copies t)) :
    HasSharing N δ := by
  refine ⟨M, _, fun t => (count s (b t.1) (copies t) : ℝ), desc,
    offset_computable s b hb, ?_, fun t => width δ s _ hd hs _ (out t.1) t.2, hq, hc, ?_⟩
  · intro t
    unfold count
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) s,
      show (0 : ℝ) ≤ s * ((copies t : ℝ) * b t.1 + 1) by positivity]
  · exact fun i => size_growth s (b i) (N i).input (fun r => M (i,r))
      (fun r => hi (i,r)) (fun r => ho (i,r))

end Noncomputability.Sharing
end

/- Noncomputability.SharingProblem -/
section
/-! # Physical input to the finite-block transfer theorem -/

noncomputable section
namespace Noncomputability.Sharing
open Nonadditivity Entropy Channels RegularizedHolevo Cyclic Finset
set_option synthInstance.maxSize 4096

namespace Recipe
variable {I E F K U : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F] [Fintype K] [Fintype U] {b n L : ℕ}

def component (s : Recipe b n L F K) (T : KrausChannel I E K) (f : F) :=
  receiver (padEnvironment T s.embed) (s.omitAt f) (s.unitaryAt f)

/-- The physical information needed for the upper bound. For each input,
all omission strings at fixed u come from one and the same joint state. -/
def BranchBounds (s : Recipe b n L F K) (T : KrausChannel I E K) (h : ℝ)
    (p : FlagLaw U) (idx : Omission n L × U ≃ F) : Prop :=
  (∀ j u, s.law.weight (idx (j,u)) = p.weight u / Fintype.card (Omission n L)) ∧
  ∀ v : I × Keys b n L → ℂ, ∀ hv : ∑ i, Complex.normSq (v i) = 1,
    ∃ ρ : U → QIT.State (Share n L → Word b),
      (∀ u, n * h ≤ Cyclic.entropy (ρ u) univ) ∧
      (∀ A, Cyclic.Balanced A → (n : ℝ) * L * b - n ≤
        flagMean p.weight (fun u => Cyclic.entropy (ρ u)) A) ∧
      ∀ j u, ((s.component T (idx (j,u))).output (pureState v hv)).vonNeumann =
        Cyclic.entropy (ρ u) (lost j)ᶜ * Real.log 2

end Recipe

/-- All the evidence is about a fixed recipe and a fixed block length. -/
structure BranchData {b L : ℕ} {F : Type} [Fintype F] [DecidableEq F]
    (T : Channel) (s : Recipe b 1 L F (Fin T.env)) (r : ℕ) where
  U : Type
  [finite : Fintype U]
  weights : FlagLaw U
  indices : Omission (r+1) L × U ≃ PositiveTensorIndex F r
  states : (s.power r).BranchBounds (positiveTensorPower T.kraus r) (T.h r) weights indices

/-- The number of public labels includes the omitted share. The branch
data can depend on the block length. The recipe cannot. -/
structure Implementation (T M : Channel) (b L : ℕ) where
  flags : Type
  [finite : Fintype flags]
  [decidable : DecidableEq flags]
  recipe : Recipe b 1 L flags (Fin T.env)
  coordinates : Channel.Relabel M.kraus (recipe.channel T.kraus)
  support : Fintype.card flags ≤ (16^(2*L*b) + 1) * (2*L + 1)
  branches : ∀ r, Nonempty (BranchData T recipe r)

/-- Sufficient physical input for the sharing step. In particular there
is no promise or capacity estimate among the requirements. -/
def UniformImplementations : Prop :=
  ∀ N : Stage → Channel, Described N → ∀ s : ℕ,
    ∃ (M : Trial → Channel) (b : Stage → ℕ), Described M ∧ Computable b ∧
      (∀ i, Scalar.log2 (N i).output ≤ b i) ∧
      ∀ t, Nonempty (Implementation ((N t.1).power t.2) (M t)
        (copies t * b t.1) (count s (b t.1) (copies t)))

end Noncomputability.Sharing
end
end

/- Noncomputability.PauliBranch -/
section
/-!
# From a one-site orbit law to the branch estimate

This step uses the same binary labels in the counting argument and the
matrix purity calculation. The input to the block may be entangled.
-/
noncomputable section
namespace Noncomputability.Sharing
open Nonadditivity Entropy Channels Cyclic Purity Survival Finset
set_option synthInstance.maxSize 4096

variable {b n L : ℕ} {U : Type} [Fintype U]

def actions (π : Fin n → Positions L)
    (g : Fin n → U → Equiv.Perm (Label b (2*L))) (i : Fin n) (u : U) :
    Selected b L ↪ Input b L := pull (encoded (π i)) (g i u)

theorem balanced_of_orbit (hb : 1 ≤ b) (hL : 2 ≤ L)
    (p : Fin n → U → ℝ) (g : Fin n → U → Equiv.Perm (Label b (2*L)))
    (law : ∀ i, OrbitLaw (p i) (g i))
    (P : Input b L → Matrix (Word b × Key b L) (Word b × Key b L) ℂ)
    (hP : TraceBasis P) (h0 : P 0 = 1)
    (A : Finset (Share n L)) (hA : Cyclic.Balanced A)
    (Q : (Fin n → Selected b L) → Matrix (Cyclic.Words (Word b) A) (Cyclic.Words (Word b) A) ℂ)
    (hQ : TraceBasis Q) (π : Fin n → Positions L)
    (ρ : QIT.State (Fin n → Word b × Key b L))
    (σ : (Fin n → U) → QIT.State (Share n L → Word b))
    (coeff : Pullback P Q (actions π g) ρ (fun u => reduced (σ u) A)) :
    (n : ℝ) * L * b - n ≤ flagMean (productLaw p) (fun u => Cyclic.entropy (σ u)) A := by
  have dim : Fintype.card (Word b) = 2^b := by
    simp only [Word, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hd : 2 ≤ Fintype.card (Word b) := by
    rw [dim]
    exact Nat.one_lt_two_pow (by omega)
  have size : Fintype.card (Word b × Key b L) = Fintype.card (Word b)^(2*L+1) := by
    simp only [Key, Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    rw [pow_succ, mul_comm]
  have surv (i : Fin n) (v : Input b L) (hv : v ≠ 0) :
      survival (p i) (actions π g i) v ≤ alpha (Fintype.card (Word b)) L := by
    rw [dim, Nat.cast_pow, Nat.cast_ofNat]
    exact survival_encoded hb hL (π i) (law i) v hv
  have bits : QIT.log2 (Fintype.card (Word b)) = b := by
    rw [dim, Nat.cast_pow, Nat.cast_ofNat, QIT.log2, Real.log_pow,
      mul_div_cancel_right₀ _ Scalar.log_two_pos.ne']
  rw [← bits]
  exact balanced_entropy hL hd size A hA p (fun i => (law i).nonneg)
    (fun i => (law i).sum) P hP h0 Q hQ (actions π g) surv ρ σ coeff

/-- Physical hypotheses on the all-share entropy and matrix coefficients.
No entropy lower bound on the selected shares is assumed. -/
theorem branch_bounds_of_orbit {F I E K : Type} [Fintype F] [DecidableEq F]
    [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E] [Fintype K]
    (s : Recipe b n L F K) (T : KrausChannel I E K) (h : ℝ)
    (hb : 1 ≤ b) (hL : 2 ≤ L) (p : Fin n → U → ℝ)
    (g : Fin n → U → Equiv.Perm (Label b (2*L))) (law : ∀ i, OrbitLaw (p i) (g i))
    (q : FlagLaw (Fin n → U)) (hq : q.weight = productLaw p)
    (idx : Omission n L × (Fin n → U) ≃ F)
    (weights : ∀ j u, s.law.weight (idx (j,u)) = q.weight u / Fintype.card (Omission n L))
    (P : Input b L → Matrix (Word b × Key b L) (Word b × Key b L) ℂ)
    (hP : TraceBasis P) (h0 : P 0 = 1)
    (states : ∀ v : I × Keys b n L → ℂ, ∀ hv : ∑ i, Complex.normSq (v i) = 1,
      ∃ (ρ : QIT.State (Fin n → Word b × Key b L))
        (σ : (Fin n → U) → QIT.State (Share n L → Word b)),
        (∀ u, n * h ≤ Cyclic.entropy (σ u) univ) ∧
        (∀ A, Cyclic.Balanced A →
          ∃ (Q : (Fin n → Selected b L) →
            Matrix (Cyclic.Words (Word b) A) (Cyclic.Words (Word b) A) ℂ)
            (π : Fin n → Positions L),
            TraceBasis Q ∧ Pullback P Q (actions π g) ρ (fun u => reduced (σ u) A)) ∧
        ∀ j u, ((s.component T (idx (j,u))).output (pureState v hv)).vonNeumann =
          Cyclic.entropy (σ u) (lost j)ᶜ * Real.log 2) :
    s.BranchBounds T h q idx := by
  refine ⟨weights, ?_⟩
  intro v hv
  obtain ⟨ρ,σ,full,act,output⟩ := states v hv
  refine ⟨σ,full,?_,output⟩
  intro A hA
  obtain ⟨Q,π,hQ,coeff⟩ := act A hA
  rw [hq]
  exact balanced_of_orbit hb hL p g law P hP h0 A hA Q hQ π ρ σ coeff

end Noncomputability.Sharing
end
end

/- Noncomputability.ProductBases -/
section
/-!
# Composition of trace bases

The Kronecker and block products preserve the dimension count and the
trace Gram identity. Index changes below always send new indices to old ones.
-/

noncomputable section
namespace Noncomputability.Purity.TraceBasis

open Nonadditivity Finset
open scoped Matrix Kronecker

variable {A B V W : Type} [Fintype A] [Fintype B] [Fintype V] [Fintype W]
  [DecidableEq V] [DecidableEq W]
  {P : V → Matrix A A ℂ} {Q : W → Matrix B B ℂ}

/-- Trace orthogonality factors across the two tensor factors. -/
theorem product (h : TraceBasis P) (g : TraceBasis Q) :
    TraceBasis (fun v : V × W ↦ P v.1 ⊗ₖ Q v.2) where
  card := by rw [Fintype.card_prod, Fintype.card_prod, h.card, g.card, mul_pow]
  gram := by
    rintro ⟨v,w⟩ ⟨v',w'⟩
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, h.gram, g.gram]
    by_cases hv : v = v' <;> by_cases hw : w = w' <;>
      simp [hv, hw, Fintype.card_prod]

/-- Change both matrix indices by the same equivalence. -/
theorem reindex (h : TraceBasis P) (e : B ≃ A) :
    TraceBasis (fun v ↦ (P v).submatrix e e) where
  card := by rw [Fintype.card_congr e, h.card]
  gram := by
    intro i j
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Fintype.card_congr e]
    exact (Equiv.sum_comp e (fun a ↦ ((P i)ᴴ * P j) a a)).trans (h.gram i j)

/-- Relabel the basis elements without changing matrix indices. -/
theorem relabel (h : TraceBasis P) (f : W ≃ V) :
    TraceBasis (fun w ↦ P (f w)) where
  card := by rw [Fintype.card_congr f, h.card]
  gram := by
    intro i j
    simpa only [f.injective.eq_iff] using h.gram (f i) (f j)

/-- The Hilbert–Schmidt inner product of block tensors is the product
of the local inner products, including the empty product. -/
theorem block_gram {I : Type} [Fintype I] [DecidableEq I]
    (X Y : I → Matrix A A ℂ) :
    ((Moment.blockTensor X)ᴴ * Moment.blockTensor Y).trace =
      ∏ i, ((X i)ᴴ * Y i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Moment.blockTensor, Matrix.of_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [Fintype.prod_sum]

/-- A possibly different trace basis at each block. -/
theorem blocks {I : Type} [Fintype I] [DecidableEq I]
    {R : I → V → Matrix A A ℂ} (h : ∀ i, TraceBasis (R i)) :
    TraceBasis (fun v : I → V ↦ Moment.blockTensor (fun i ↦ R i (v i))) where
  card := by
    rcases isEmpty_or_nonempty I with h₀ | h₁
    · simp
    · obtain ⟨i⟩ := h₁
      simp [(h i).card, ← pow_mul, Nat.mul_comm 2 (Fintype.card I)]
  gram := by
    intro x y
    rw [block_gram]
    simp_rw [fun i ↦ (h i).gram (x i) (y i)]
    simp [Fintype.prod_ite_zero, funext_iff]

/-- Tensor the same basis over a block of arbitrary length. -/
theorem block (h : TraceBasis P) (n : ℕ) :
    TraceBasis (fun v : Fin n → V ↦ Moment.blockTensor (fun i ↦ P (v i))) :=
  blocks (R := fun _ : Fin n ↦ P) fun _ ↦ h

end Noncomputability.Purity.TraceBasis
end
end

/- Noncomputability.BlockObservables -/
section
/-! # Observables on a joint block of selected shares -/

noncomputable section
namespace Noncomputability.Purity

open Nonadditivity Finset Cyclic
open scoped Matrix Kronecker

variable {A B D I : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D] [DecidableEq I]

omit [DecidableEq A] [DecidableEq B] in
theorem trace_relabel (e : A ≃ B) (X Y : Matrix B B ℂ) :
    (X.submatrix e e * Y.submatrix e e).trace = (X * Y).trace := by
  rw [Matrix.submatrix_mul_equiv]
  exact e.sum_comp (fun i => (X * Y) i i)

theorem trace_marginal (ρ : QIT.State (A × B)) (P : Matrix A A ℂ) :
    (ρ.marginalA.matrix * P).trace =
      (ρ.matrix * (P ⊗ₖ (1 : Matrix B B ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, QIT.State.marginalA_matrix,
    QIT.partialTraceB, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, sum_mul]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq A] in
/-- The reduced expectation equals a full expectation in any coordinates.
Only the observable is required to act trivially on the discarded shares. -/
theorem trace_reduced (ρ : QIT.State (I → D)) (T : Finset I)
    (P : Matrix (Words D T) (Words D T) ℂ) (e : A ≃ (I → D)) (Q : Matrix A A ℂ)
    (h : ∀ x y, Q x y = if (cut D T (e x)).2 = (cut D T (e y)).2 then
      P (cut D T (e x)).1 (cut D T (e y)).1 else 0) :
    ((reduced ρ T).matrix * P).trace = (ρ.matrix.submatrix e e * Q).trace := by
  let f := e.trans (cut D T)
  have hp : Q = (P ⊗ₖ (1 : Matrix (Words D Tᶜ) (Words D Tᶜ) ℂ)).submatrix f f := by
    ext x y : 1
    simp [h, f, Matrix.one_apply]
  have he : ρ.matrix.submatrix e e = (ρ.reindex (cut D T)).matrix.submatrix f f := by
    ext x y : 1
    simp [f]
  rw [reduced, trace_marginal, hp, he, trace_relabel]

omit [DecidableEq A] in
theorem block_mul (X Y : I → Matrix A A ℂ) :
    Moment.blockTensor X * Moment.blockTensor Y = Moment.blockTensor (fun i => X i * Y i) := by
  ext x y : 1
  simp only [Moment.blockTensor, Matrix.of_apply, Matrix.mul_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (a : A) => X i (x i) a * Y i a (y i))).symm

omit [DecidableEq A] [DecidableEq I] [Fintype A] in
theorem block_adjoint (X : I → Matrix A A ℂ) :
    (Moment.blockTensor X)ᴴ = Moment.blockTensor (fun i => (X i)ᴴ) := by
  ext x y : 1
  simp [Moment.blockTensor, star_prod]

omit [DecidableEq A] in
/-- One overall scalar of modulus one cancels on taking a squared coefficient.
Here ρ can be any joint matrix, including a state entangled across the block. -/
theorem coefficient (ρ : Matrix (I → A) (I → A) ℂ) (U P Q : I → Matrix A A ℂ)
    (c : I → ℂ) (hc : ∀ i, Complex.normSq (c i) = 1)
    (hp : ∀ i, (U i)ᴴ * Q i * U i = c i • P i) :
    Complex.normSq (Moment.blockTensor U * ρ * (Moment.blockTensor U)ᴴ *
      Moment.blockTensor Q).trace = Complex.normSq (ρ * Moment.blockTensor P).trace := by
  have transport : (Moment.blockTensor U)ᴴ * Moment.blockTensor Q * Moment.blockTensor U =
      (∏ i, c i) • Moment.blockTensor P := by
    rw [block_adjoint, block_mul, block_mul]
    ext x y : 1
    simp [Moment.blockTensor, hp, prod_mul_distrib]
  rw [Matrix.mul_assoc _ (Moment.blockTensor U)ᴴ, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, transport, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, map_mul, map_prod]
  simp [hc]

end Noncomputability.Purity
end
end

/- Noncomputability.ShareState -/
section
/-! # All shares before discarding any register

An arbitrary joint input on the data and the keys is conjugated by the
chosen key unitaries. At each use the same computational basis permutation
then encodes the data and the key into 2L+1 shares.
-/
noncomputable section
namespace Noncomputability.Sharing
open Nonadditivity Cyclic Purity
open scoped Matrix Kronecker ComplexOrder
variable {b L n : ℕ}

abbrev LocalGate (b L : ℕ) := unitary (Matrix (Key b L) (Key b L) ℂ)

def keyGate (U : LocalGate b L) :=
  (1 : Matrix (Word b) (Word b) ℂ) ⊗ₖ U.val

def blockGate (U : Fin n → LocalGate b L) :=
  Moment.blockTensor (fun i => keyGate (U i))

theorem blockGate_isometry (U : Fin n → LocalGate b L) :
    (blockGate U)ᴴ * blockGate U = 1 := by
  have hu (V : LocalGate b L) : V.valᴴ * V.val = 1 := V.property.1
  have h (V : LocalGate b L) : (keyGate V)ᴴ * keyGate V = 1 := by
    rw [keyGate, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, hu, Matrix.one_kronecker_one]
  rw [blockGate, block_adjoint, block_mul]
  ext x y : 1
  simp [Moment.blockTensor, h, Matrix.one_apply, Fintype.prod_ite_zero, funext_iff]

def allShares (b n L : ℕ) :
    (Fin n → Word b × Key b L) ≃ (Share n L → Word b) :=
  (Equiv.piCongrRight (fun _ => encoder b L)).trans (Equiv.curry _ _ _).symm

def transformed (ρ : QIT.State (Fin n → Word b × Key b L)) (U : Fin n → LocalGate b L) :
    QIT.State (Fin n → Word b × Key b L) where
  matrix := blockGate U * ρ.matrix * (blockGate U)ᴴ
  pos := ρ.pos.mul_mul_conjTranspose_same _
  trace_eq_one := by
    rw [Matrix.trace_mul_cycle, blockGate_isometry, Matrix.one_mul, ρ.trace_eq_one]

def shareState (ρ : QIT.State (Fin n → Word b × Key b L)) (U : Fin n → LocalGate b L) :
    QIT.State (Share n L → Word b) :=
  (transformed ρ U).reindex (allShares b n L)

theorem shareState_matrix (ρ : QIT.State (Fin n → Word b × Key b L)) (U : Fin n → LocalGate b L) :
    (shareState ρ U).matrix.submatrix (allShares b n L) (allShares b n L) =
      blockGate U * ρ.matrix * (blockGate U)ᴴ := by
  ext x y : 1
  simp only [shareState, QIT.State.reindex_matrix, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, transformed]

end Noncomputability.Sharing
end
end

/- Noncomputability.BalancedPositions -/
section
/-! # Selected coordinates of a balanced set of shares

The cyclic entropy estimate describes a subsystem by a subset of all
share indices. The Pauli calculation uses L+1 registers at each site.
Here the same choice of order is used for both descriptions and for
both halves of each Pauli label.
-/
noncomputable section
namespace Noncomputability.Sharing

open Cyclic Survival Finset
set_option synthInstance.maxSize 4096

variable {n L b : ℕ} {A : Finset (Share n L)}

private def keptOrder (hA : Cyclic.Balanced A) (i : Fin n) :
    {j // (i,j) ∈ A} ≃ Fin L ⊕ Unit :=
  Fintype.equivOfCardEq (by rw [Fintype.card_subtype, hA i]; simp)

private def discardedOrder (hA : Cyclic.Balanced A) (i : Fin n) :
    {j // (i,j) ∉ A} ≃ Fin L :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype, hA i,
      Fintype.card_fin, Fintype.card_fin]
    omega)

/-- Selected positions occupy the left summand of the encoding order.
The right summand contains precisely the discarded shares. -/
def balancedPositions (hA : Cyclic.Balanced A) (i : Fin n) : Positions L :=
  (Equiv.sumCompl fun j => (i,j) ∈ A).symm.trans
    (Equiv.sumCongr (keptOrder hA i) (discardedOrder hA i))

theorem balancedPositions_mem (hA : Cyclic.Balanced A) (i : Fin n)
    (j : Fin (2*L+1)) :
    (i,j) ∈ A ↔ ∃ t, balancedPositions hA i j = .inl t := by
  by_cases h : (i,j) ∈ A <;> simp [balancedPositions, h]

/-- Coordinate map on the retained shares, before choosing their alphabet. -/
def selectedCoordinate (hA : Cyclic.Balanced A) : ↥A ≃ Fin n × (Fin L ⊕ Unit) where
  toFun a := (a.val.1, keptOrder hA a.val.1 ⟨a.val.2, a.property⟩)
  invFun c := ⟨(c.1, ((keptOrder hA c.1).symm c.2).val),
    ((keptOrder hA c.1).symm c.2).property⟩
  left_inv a := by simp
  right_inv c := by simp

theorem selectedCoordinate_symm (hA : Cyclic.Balanced A) (i : Fin n) (t : Fin L ⊕ Unit) :
    ((selectedCoordinate hA).symm (i,t)).val = (i,(balancedPositions hA i).symm (.inl t)) :=
  rfl

/-- L ordinary positions and the distinguished final position, as in
the definition of Survival.Selected. -/
abbrev SelectedWords (b L : ℕ) := Rows b L × Word b

private def splitWords (b n L : ℕ) :
    (Fin n × (Fin L ⊕ Unit) → Word b) ≃ (Fin n → SelectedWords b L) where
  toFun x i := (fun j => x (i,.inl j), x (i,.inr ()))
  invFun y c := Sum.elim (y c.1).1 (fun _ => (y c.1).2) c.2
  left_inv x := by
    funext c
    rcases c with ⟨i,j|⟨⟩⟩ <;> rfl
  right_inv _ := rfl

/-- Reindex the basis of the reduced state as a product of local bases. -/
def selectedWords (b : ℕ) (hA : Cyclic.Balanced A) :
    Cyclic.Words (Word b) A ≃ (Fin n → SelectedWords b L) :=
  (Equiv.arrowCongr (selectedCoordinate hA) (Equiv.refl (Word b))).trans (splitWords b n L)

theorem selectedWords_cut (hA : Cyclic.Balanced A) (x : Share n L → Word b) (i : Fin n) :
    selectedWords b hA ((cut (Word b) A x).1) i =
      (fun j => x (i,(balancedPositions hA i).symm (.inl (.inl j))),
        x (i,(balancedPositions hA i).symm (.inl (.inr ())))) := rfl

/-- Extending by identities on the complement is exactly the inverse
of the quantum cut with zero discarded label. -/
theorem cut_extend (hA : Cyclic.Balanced A) (w : Fin n → SelectedWords b L)
    (i : Fin n) (j : Fin (2*L+1)) :
    (cut (Word b) A).symm ((selectedWords b hA).symm w, 0) (i,j) =
      Survival.extend (balancedPositions hA i) (w i).1 (w i).2 j := by
  by_cases h : (i,j) ∈ A <;>
    simp [cut, balancedPositions, Survival.extend, selectedWords, selectedCoordinate,
      splitWords, h]
  rfl

/-- Reassemble a local string in the ordering of the standard Pauli basis. -/
def joinWords (b L : ℕ) : SelectedWords b L ≃ Rows b (L+1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Word b))

@[simp] theorem joinWords_first (w : SelectedWords b L) (j : Fin L) :
    joinWords b L w j.castSucc = w.1 j := by simp [joinWords, Fin.snocEquiv]

@[simp] theorem joinWords_last (w : SelectedWords b L) :
    joinWords b L w (Fin.last _) = w.2 := by simp [joinWords, Fin.snocEquiv]

def selectedRows (b : ℕ) (hA : Cyclic.Balanced A) :
    Cyclic.Words (Word b) A ≃ (Fin n → Rows b (L+1)) :=
  (selectedWords b hA).trans (Equiv.piCongrRight fun _ => joinWords b L)

/-- Regroup the two selected strings in shift-then-phase order. -/
def selectedLabels (b L : ℕ) : Selected b L ≃ Label b (L+1) :=
  let e : Selected b L ≃ SelectedWords b L × SelectedWords b L :=
    ⟨fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)),
     fun z => ((z.1.1,z.2.1),(z.1.2,z.2.2)), fun _ => rfl, fun _ => rfl⟩
  e.trans (Equiv.prodCongr (joinWords b L) (joinWords b L))

private theorem selectedRows_add (hA : Cyclic.Balanced A) (x y : Cyclic.Words (Word b) A) :
    selectedRows b hA (x+y) = selectedRows b hA x + selectedRows b hA y := by
  funext i j
  change joinWords b L (selectedWords b hA (x+y) i) j =
    joinWords b L (selectedWords b hA x i) j + joinWords b L (selectedWords b hA y i) j
  refine Fin.lastCases ?_ (fun s => ?_) j
  · rw [joinWords_last, joinWords_last, joinWords_last]
    rfl
  · rw [joinWords_first, joinWords_first, joinWords_first]
    rfl

theorem selected_shift (hA : Cyclic.Balanced A) (w : Fin n → SelectedWords b L)
    (x y : Share n L → Word b) :
    (∀ i, (fun j => x (i,j)) = (fun j => y (i,j)) +
      Survival.extend (balancedPositions hA i) (w i).1 (w i).2) ↔
    (cut (Word b) A x).2 = (cut (Word b) A y).2 ∧
    (∀ i, selectedRows b hA (cut (Word b) A x).1 i =
      selectedRows b hA (cut (Word b) A y).1 i + joinWords b L (w i)) := by
  let c := cut (Word b) A
  let u := (selectedWords b hA).symm w
  have full : (∀ i, (fun j => x (i,j)) = (fun j => y (i,j)) +
      Survival.extend (balancedPositions hA i) (w i).1 (w i).2) ↔
      x = y + c.symm (u,0) := by
    constructor
    · intro h
      funext a
      rcases a with ⟨i,j⟩
      change x (i,j) = y (i,j) + c.symm (u,0) (i,j)
      rw [show c.symm (u,0) (i,j) = _ from cut_extend hA w i j]
      exact congrFun (h i) j
    · rintro rfl i
      funext j
      change y (i,j) + c.symm (u,0) (i,j) = y (i,j) + _
      rw [show c.symm (u,0) (i,j) = _ from cut_extend hA w i j]
  have add (r s) : c (r + s) = c r + c s := rfl
  rw [full, ← c.injective.eq_iff, add, c.apply_symm_apply, Prod.ext_iff]
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rw [and_comm, ← (selectedRows b hA).injective.eq_iff, selectedRows_add]
  have hu : selectedRows b hA u = fun i => joinWords b L (w i) := by
    simp [u, selectedRows]
    rfl
  rw [hu]
  apply and_congr_right'
  exact funext_iff

theorem selected_phase (hA : Cyclic.Balanced A) (w : SelectedWords b L)
    (x : Share n L → Word b) (i : Fin n) :
    parity (Survival.extend (balancedPositions hA i) w.1 w.2, fun j => x (i,j)) =
      parity (joinWords b L w, selectedRows b hA (cut (Word b) A x).1 i) := by
  let π := balancedPositions hA i
  let f (t : (Fin L ⊕ Unit) ⊕ Fin L) :=
    dot (Sum.elim (Sum.elim w.1 (fun _ => w.2)) (fun _ => 0) t) (x (i,π.symm t))
  have eq : parity (Survival.extend π w.1 w.2, fun j => x (i,j)) = ∑ t, f t := by
    rw [← Equiv.sum_comp π]
    simp [f, parity, Survival.extend]
  refine eq.trans ?_
  change _ = parity (joinWords b L w, joinWords b L (selectedWords b hA (cut (Word b) A x).1 i))
  unfold parity
  rw [Fin.sum_univ_castSucc]
  simp [f, π, Fintype.sum_sum_type, selectedWords_cut, dot]

/-- A Pauli supported on the selected shares is the identity elsewhere. -/
def expandedLabel (π : Positions L) (z : Selected b L) : Label b (2*L+1) :=
  (Survival.extend π z.1.1 z.2.1, Survival.extend π z.1.2 z.2.2)

/-- Product Pauli matrices in the order of the actual reduced state. -/
def selectedBasis (hA : Cyclic.Balanced A) (z : Fin n → Selected b L) :
    Matrix (Cyclic.Words (Word b) A) (Cyclic.Words (Word b) A) ℂ :=
  (Nonadditivity.Moment.blockTensor (fun i => RealPauli.W (selectedLabels b L (z i)))).submatrix
    (selectedRows b hA) (selectedRows b hA)

/-- Matrix entries of a Pauli extended by the identity on the discarded
registers, with each side in its own coordinate order. -/
theorem selected_block_entry (hA : Cyclic.Balanced A) (z : Fin n → Selected b L)
    (x y : Share n L → Word b) :
    (∏ i, RealPauli.W (expandedLabel (balancedPositions hA i) (z i))
      (fun j => x (i,j)) (fun j => y (i,j))) =
    if (cut (Word b) A x).2 = (cut (Word b) A y).2 then
      selectedBasis hA z (cut (Word b) A x).1 (cut (Word b) A y).1 else 0 := by
  let u (i : Fin n) : SelectedWords b L := ((z i).1.1,(z i).2.1)
  let v (i : Fin n) : SelectedWords b L := ((z i).1.2,(z i).2.2)
  have hshift : (∀ i, (fun j => x (i,j)) = (fun j => y (i,j)) +
      (expandedLabel (balancedPositions hA i) (z i)).1) ↔
      (cut (Word b) A x).2 = (cut (Word b) A y).2 ∧
      (∀ i, selectedRows b hA (cut (Word b) A x).1 i =
        selectedRows b hA (cut (Word b) A y).1 i + (selectedLabels b L (z i)).1) :=
    selected_shift hA u x y
  have hphase (i : Fin n) := selected_phase hA (v i) y i
  simp only [selectedBasis, Matrix.submatrix_apply, Nonadditivity.Moment.blockTensor,
    Matrix.of_apply, RealPauli.W_apply, Fintype.prod_ite_zero]
  by_cases hc : (cut (Word b) A x).2 = (cut (Word b) A y).2
  · rw [if_pos hc]
    by_cases h : ∀ i, (fun j => x (i,j)) = (fun j => y (i,j)) +
        (expandedLabel (balancedPositions hA i) (z i)).1
    · rw [if_pos h, if_pos (hshift.mp h).2]
      exact prod_congr rfl (fun i _ => congrArg RealPauli.sign (hphase i))
    · rw [if_neg h, if_neg (fun k => h (hshift.mpr ⟨hc,k⟩))]
  · rw [if_neg hc, if_neg (fun h => hc (hshift.mp h).1)]

theorem selectedBasis_traceBasis (hA : Cyclic.Balanced A) :
    Purity.TraceBasis (selectedBasis (b := b) hA) :=
  (((RealPauli.W_basis (b := b) (m := L+1)).relabel (selectedLabels b L)).block n).reindex
    (selectedRows b hA)

end Noncomputability.Sharing
end
end

/- Noncomputability.EncodedPauli -/
section
/-!
# Pulling one selected Pauli back to the data and key

The inverse sharing permutation acts on shifts. Its transpose acts on
phase labels. Undoing the key unitary introduces one overall sign.
-/
noncomputable section
namespace Noncomputability.RealPauli
open Survival Sharing Purity
open scoped Matrix Kronecker

variable {b L : ℕ}

def singleW (z : Single b) : Matrix (Word b) (Word b) ℂ :=
  fun i j => if i = j + z.1 then sign (dot z.2 j) else 0

def inputW (v : Input b L) := singleW v.1 ⊗ₖ W v.2

theorem single_basis : TraceBasis (singleW (b := b)) := by
  let e : Word b ≃ Rows b 1 := (Equiv.funUnique (Fin 1) (Word b)).symm
  have he (x : Word b) (i : Fin 1) : e x i = x := by
    have h : i = default := Subsingleton.elim i _
    subst i
    exact (Equiv.funUnique (Fin 1) (Word b)).apply_symm_apply x
  have eq : singleW (b := b) = fun z : Single b =>
      (W (e z.1, e z.2)).submatrix e e := by
    funext z
    ext i j : 1
    have iff : e i = e j + e z.1 ↔ i = j + z.1 := by
      simp [funext_iff, he]
    simp [singleW, W, iff, parity, he]
  rw [eq]
  exact (W_basis.reindex e).relabel (e.prodCongr e)

theorem input_basis : TraceBasis (inputW (b := b) (L := L)) :=
  single_basis.product W_basis

@[simp] theorem input_zero : inputW (0 : Input b L) = 1 := by
  have h : singleW (0 : Single b) = 1 := by
    ext i j : 1
    simp [singleW, dot, Matrix.one_apply]
  simp [inputW, h]

private theorem encoder_add (x y : Word b × Key b L) :
    encoder b L (x+y) = encoder b L x + encoder b L y := by
  funext i
  change encode (x.1+y.1) (x.2+y.2) i = encode x.1 x.2 i + encode y.1 y.2 i
  refine Fin.lastCases ?_ (fun j => ?_) i <;>
    simp only [encode, pad, Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply,
      Finset.sum_add_distrib] <;> abel

/-- The deterministic encoding gives exact equality even before squaring. -/
theorem encoded_pull (π : Positions L) (w : Selected b L) :
    (W (expandedLabel π w)).submatrix (encoder b L) (encoder b L) = inputW (encoded π w) := by
  let u := (expandedLabel π w).1
  let v := (expandedLabel π w).2
  let a := (encoder b L).symm u
  ext i j : 1
  have h : encoder b L i = encoder b L j + u ↔
      i.1 = j.1 + a.1 ∧ i.2 = j.2 + a.2 := by
    have he : encoder b L (j+a) = encoder b L j + u := by
      rw [encoder_add, show encoder b L a = u from (encoder b L).apply_symm_apply _]
    rw [← he, (encoder b L).injective.eq_iff, Prod.ext_iff]
    rfl
  have phase : parity (v, encoder b L j) =
      dot (∑ t, v t) j.1 + parity (phaseKey v, j.2) := by
    have comm {m : ℕ} (x y : Rows b m) : parity (x,y) = parity (y,x) := by
      simp only [parity, dot, mul_comm]
    rw [comm, comm (phaseKey v)]
    change parity (encode j.1 j.2, v) = _
    rw [pairing]
    simp only [dot, mul_comm]
  change (if encoder b L i = encoder b L j + u then sign (parity (v, encoder b L j)) else 0) =
    (if i.1 = j.1 + a.1 then sign (dot (∑ t, v t) j.1) else 0) *
      (if i.2 = j.2 + a.2 then sign (parity (phaseKey v, j.2)) else 0)
  by_cases hx : i.1 = j.1 + a.1 <;> by_cases hy : i.2 = j.2 + a.2 <;> simp [h, phase, sign_add, hx, hy]

theorem site_pull (π : Positions L) {g : LabelGroup b (2*L)}
    {s : Label b (2*L) → ZMod 2} {U : unitary (Register b (2*L))}
    (h : ∀ x, U.val * W x * U.valᴴ = sign (s x) • W (g.val x)) (w : Selected b L) :
    (keyGate U)ᴴ * (W (expandedLabel π w)).submatrix (encoder b L) (encoder b L) * keyGate U =
      sign (s (g.val.symm (encoded π w).2)) • inputW (pull (encoded π) g.val w) := by
  rw [encoded_pull, keyGate, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, inputW,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
    undo h, Matrix.kronecker_smul]
  rfl

end Noncomputability.RealPauli
end
end

/- Noncomputability.PhysicalShares -/
section
/-!
# The complementary-share bound for arbitrary entangled inputs

The choice of flags depends only on the width and the number of shares.
A pulled-back block observable has one sign, which cancels in its squared
coefficient. No factorization of the input density matrix is used.
-/
noncomputable section
namespace Noncomputability.Sharing
open Nonadditivity Cyclic Purity Survival RealPauli
open scoped Matrix
set_option synthInstance.maxSize 4096

variable {b L n k : ℕ}

set_option maxHeartbeats 1000000 in
theorem share_coeff (ρ : QIT.State (Fin n → Word b × Key b L))
    (g : Fin k → LabelGroup b (2*L)) (s : Fin k → Label b (2*L) → ZMod 2)
    (U : Fin k → LocalGate b L)
    (conj : ∀ i x, (U i).val * W x * (U i).valᴴ = sign (s i x) • W ((g i).val x))
    {A : Finset (Share n L)} (hA : Balanced A) :
    Pullback inputW (selectedBasis hA) (actions (balancedPositions hA) (fun _ i => (g i).val)) ρ
      (fun u => reduced (shareState ρ (fun j => U (u j))) A) := by
  intro u y
  let π := balancedPositions hA
  let X := fun j => keyGate (U (u j))
  let Q := fun j => (W (expandedLabel (π j) (y j))).submatrix (encoder b L) (encoder b L)
  let P := fun j => inputW (pull (encoded (π j)) (g (u j)).val (y j))
  let c := fun j => sign (s (u j) ((g (u j)).val.symm (encoded (π j) (y j)).2))
  let e := allShares b n L
  have liftQ (x z) : Moment.blockTensor Q x z =
      if (cut (Word b) A (e x)).2 = (cut (Word b) A (e z)).2 then
        selectedBasis hA y (cut (Word b) A (e x)).1 (cut (Word b) A (e z)).1 else 0 :=
    selected_block_entry hA y (e x) (e z)
  rw [trace_reduced _ _ _ e _ liftQ, shareState_matrix]
  exact coefficient ρ.matrix X P Q c (fun _ => sign_normSq _)
    (fun j => site_pull (π j) (g := g (u j)) (s := s (u j)) (U := U (u j)) (conj (u j)) (y j))

/-- For every width, one short ensemble works simultaneously for all joint
states and all balanced subsets. Each conjugation has dyadic coefficients. -/
theorem physical_shares {b L : ℕ} (hb : 1 ≤ b) (hL : 2 ≤ L) :
    ∃ (k : ℕ) (p : Fin k → ℚ) (U : Fin k → LocalGate b L),
      k ≤ 16 ^ (b * (2*L)) + 1 ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      (∀ i a c, ((U i).val a c).im = 0) ∧
      (∀ i x y a c, ∃ t : ℤ,
        (U i).val a x * star ((U i).val c y) = (t : ℂ) / 2 ^ (b * (2*L))) ∧
      ∀ (n : ℕ) (ρ : QIT.State (Fin n → Word b × Key b L))
        (A : Finset (Share n L)), Balanced A →
        (n : ℝ) * L * b - n ≤
        flagMean (productLaw (fun _ : Fin n => fun i => (p i : ℝ)))
          (fun u => Cyclic.entropy (shareState ρ (fun j => U (u j)))) A := by
  obtain ⟨k,g,p,U,s,hk,_,pos,total,law,hr,conj⟩ := short_cliffords b (2*L)
  refine ⟨k,p,U,hk,pos,total,hr,?_,?_⟩
  · intro i x y a c
    refine ⟨conjugateNumerator (g i).val (s i) x y a c, ?_⟩
    rw [entry_product (g i).val (s i) (U i).val (conj i) x y a c]
    simp [conjugateCoeff]
  · intro n ρ A hA
    exact balanced_of_orbit hb hL (fun _ i => (p i : ℝ)) (fun _ i => (g i).val)
      (fun _ => law) inputW input_basis input_zero A hA (selectedBasis hA)
      (selectedBasis_traceBasis hA) (balancedPositions hA) ρ
      (fun u => shareState ρ (fun j => U (u j))) (share_coeff ρ g s U conj hA)

end Noncomputability.Sharing
end
end

/- Noncomputability.FullShares -/
section
/-!
# Entropy of the full array of shares

No register remains in the complementary subsystem of the full array.
The key gate preserves the characteristic polynomial of the joint state,
and the computational basis encoding only changes coordinates.
-/

namespace Noncomputability.Sharing
open Cyclic Finset
open scoped Matrix ComplexOrder

private theorem marginal_unique {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Unique B] (ρ : QIT.State (A × B)) :
    ρ.marginalA.vonNeumann = ρ.vonNeumann := by
  have h : ρ.marginalA = ρ.reindex (Equiv.prodUnique A B) := by
    apply QIT.State.ext
    ext i j : 1
    simp only [QIT.State.marginalA_matrix, QIT.partialTraceB, Fintype.sum_unique,
      QIT.State.reindex_matrix, Matrix.submatrix_apply, Equiv.prodUnique_symm_apply]
  rw [h, QIT.State.vonNeumann_reindex]

/-- Entropy on the full set of registers is the entropy of the joint state. -/
theorem entropy_univ {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    (ρ : QIT.State (I → D)) : Cyclic.entropy ρ univ = ρ.vonNeumann := by
  letI : IsEmpty ↥((univ : Finset I)ᶜ) :=
    ⟨fun i => mem_compl.mp i.property (mem_univ _)⟩
  rw [Cyclic.entropy, marginal_unique, QIT.State.vonNeumann_reindex]

/-- Entropy invariance under a square isometry, by similarity of the spectra. -/
theorem entropy_conjugation {A : Type} [Fintype A] [DecidableEq A] (ρ σ : QIT.State A)
    (V : Matrix A A ℂ) (hV : Vᴴ * V = 1) (hσ : σ.matrix = V * ρ.matrix * Vᴴ) :
    σ.vonNeumann = ρ.vonNeumann := by
  have hc : σ.matrix.charpoly = ρ.matrix.charpoly := by
    rw [hσ, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have he : QIT.eigenvalueMultiset σ.pos.isHermitian =
      QIT.eigenvalueMultiset ρ.pos.isHermitian := by
    apply Multiset.map_injective (f := RCLike.ofReal (K := ℂ))
      (RCLike.ofReal_injective (K := ℂ))
    unfold QIT.eigenvalueMultiset
    rw [Multiset.map_map, Multiset.map_map, ← σ.pos.isHermitian.roots_charpoly_eq_eigenvalues,
      ← ρ.pos.isHermitian.roots_charpoly_eq_eigenvalues, hc]
  rw [QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset,
    QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset, he]

/-- This holds for every joint input, including entanglement between keys,
data registers and different uses, for each individual choice of gates. -/
theorem shareState_entropy {b L n : ℕ} (ρ : QIT.State (Fin n → Word b × Key b L))
    (U : Fin n → LocalGate b L) :
    Cyclic.entropy (shareState ρ U) univ = ρ.vonNeumann := by
  rw [entropy_univ, shareState, QIT.State.vonNeumann_reindex]
  exact entropy_conjugation ρ (transformed ρ U) (blockGate U) (blockGate_isometry U) rfl

end Noncomputability.Sharing
end

/- Noncomputability.Routing -/
section
/-! # Routing fixed omissions on the entire block of shares -/
noncomputable section
namespace Noncomputability.Sharing
open Cyclic Finset
variable {b n L : ℕ} (j : Omission n L)

def groupBK (b n L : ℕ) :
    (Fin n → Word b × Key b L) ≃ Words b n × Keys b n L :=
  Equiv.arrowProdEquivProdArrow _ _ _

def route (b : ℕ) (j : Omission n L) :
    (Share n L → Word b) ≃ Words b n × Keys b n L :=
  ((allShares b n L).symm.trans (groupBK b n L)).trans (block b j)

private def keptIndex : Fin n × Fin (2*L) ≃ ↥((lost j)ᶜ) :=
  Equiv.ofBijective (fun x => ⟨(x.1, (j x.1).succAbove x.2),
    mem_compl.mpr fun h => (j x.1).ne_succAbove _ ((mem_lost _ _).mp h)⟩)
    (by
      apply (Fintype.bijective_iff_injective_and_card _).2
      refine ⟨?_, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, card_receiver]⟩
      rintro ⟨i,x⟩ ⟨t,y⟩ h
      have e : (i,(j i).succAbove x) = (t,(j t).succAbove y) := congrArg Subtype.val h
      obtain ⟨rfl, he⟩ := Prod.mk.inj e
      exact Prod.ext rfl (Fin.succAbove_right_injective he))

private def lostIndex : Fin n ≃ ↥(((lost j)ᶜ)ᶜ) where
  toFun i := ⟨(i,j i), by simp⟩
  invFun i := i.val.1
  left_inv _ := rfl
  right_inv i := by
    apply Subtype.ext
    exact Prod.ext rfl ((mem_lost _ _).mp (by simpa only [compl_compl] using i.property))

private def retained (b : ℕ) : Cyclic.Words (Word b) (lost j)ᶜ ≃ Keys b n L :=
  ((keptIndex j).symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)

private def removed (b : ℕ) : Cyclic.Words (Word b) ((lost j)ᶜ)ᶜ ≃ Words b n :=
  (lostIndex j).symm.arrowCongr (Equiv.refl _)

private theorem rearrange :
    (route b j).trans (Equiv.prodComm _ _) =
      (cut (Word b) (lost j)ᶜ).trans ((retained j b).prodCongr (removed j b)) := by
  apply Equiv.ext
  intro x
  obtain ⟨y,rfl⟩ := (allShares b n L).surjective x
  simp only [route, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem routed_entropy (σ : QIT.State (Share n L → Word b)) :
    (σ.reindex (route b j)).marginalB.vonNeumann = Cyclic.entropy σ (lost j)ᶜ := by
  have h : (σ.reindex (route b j)).marginalB =
      (σ.reindex ((route b j).trans (Equiv.prodComm _ _))).marginalA := by
    apply QIT.State.ext
    rfl
  have hr : σ.reindex ((cut (Word b) (lost j)ᶜ).trans ((retained j b).prodCongr (removed j b))) =
      (σ.reindex (cut (Word b) (lost j)ᶜ)).reindex ((retained j b).prodCongr (removed j b)) := by
    apply QIT.State.ext
    rfl
  rw [h, rearrange, hr, QIT.State.marginalA_reindex_prodCongr, QIT.State.vonNeumann_reindex]
  rfl

end Noncomputability.Sharing
end
end

/- Noncomputability.ReceiverState -/
section
/-! # Identifying the physical receiver with a marginal of the share state -/
noncomputable section
namespace Noncomputability.Sharing
open Nonadditivity Channels Entropy Cyclic
open scoped Matrix Kronecker
set_option synthInstance.maxSize 4096

variable {b n L : ℕ} {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  (N : KrausChannel I E (Words b n)) (j : Omission n L)
  (V : KeyUnitary b n L) (X : QIT.CMatrix (I × Keys b n L))

omit [DecidableEq E] in
/-- The branch map on an arbitrary operator, before the sum over flags. -/
theorem receiver_map :
    (receiver N j V).map X =
      QIT.partialTraceA (((N.complementary.tensor (KrausChannel.unitaryChannel V)).map X).submatrix
        (block b j).symm (block b j).symm) := by
  ext a c : 1
  simp only [receiver, encodeChannel, KrausChannel.map, Fintype.sum_prod_type,
    Fintype.sum_unique, QIT.partialTraceA, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [Finset.sum_comm]
  rfl

omit [DecidableEq E] in
private theorem key_action :
    (N.complementary.tensor (KrausChannel.unitaryChannel V)).map X =
      ((1 : QIT.CMatrix (Words b n)) ⊗ₖ V.val) *
        (N.complementary.tensor (KrausChannel.unitaryChannel (1 : KeyUnitary b n L))).map X *
      ((1 : QIT.CMatrix (Words b n)) ⊗ₖ V.val)ᴴ := by
  simp only [KrausChannel.map, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  let B := (N.complementary.tensor (KrausChannel.unitaryChannel (1 : KeyUnitary b n L))).kraus a
  have h : (N.complementary.tensor (KrausChannel.unitaryChannel V)).kraus a =
      ((1 : QIT.CMatrix (Words b n)) ⊗ₖ V.val) * B := by
    change N.complementary.kraus a.1 ⊗ₖ V.val =
      _ * (N.complementary.kraus a.1 ⊗ₖ (1 : QIT.CMatrix (Keys b n L)))
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [h, Matrix.conjTranspose_mul]
  simp only [B, Matrix.mul_assoc]

private theorem factor_gate (U : Fin n → LocalGate b L)
    (hV : V.val = Moment.blockTensor (fun i => (U i).val)) :
    blockGate U = ((1 : QIT.CMatrix (Words b n)) ⊗ₖ V.val).submatrix
      (groupBK b n L) (groupBK b n L) := by
  ext x y : 1
  rw [hV]
  change (∏ i, ((1 : QIT.CMatrix (Word b)) (x i).1 (y i).1 * (U i).val (x i).2 (y i).2)) =
    (1 : QIT.CMatrix (Words b n)) (fun i => (x i).1) (fun i => (y i).1) *
      ∏ i, (U i).val (x i).2 (y i).2
  simp [Matrix.one_apply, Fintype.prod_ite_zero, funext_iff]

omit [DecidableEq E] in
theorem receiver_state (ρ : QIT.State (Fin n → Word b × Key b L))
    (hρ : ρ.matrix =
      ((N.complementary.tensor (KrausChannel.unitaryChannel (1 : KeyUnitary b n L))).map X).submatrix
        (groupBK b n L) (groupBK b n L))
    (U : Fin n → LocalGate b L) (hV : V.val = Moment.blockTensor (fun i => (U i).val)) :
    (receiver N j V).map X = ((shareState ρ U).reindex (route b j)).marginalB.matrix := by
  have he : (shareState ρ U).reindex (route b j) =
      (transformed ρ U).reindex ((groupBK b n L).trans (block b j)) := by
    apply QIT.State.ext
    ext x y : 1
    simp [shareState, route]
  rw [he, receiver_map, QIT.State.marginalB_matrix, QIT.State.reindex_matrix]
  have h : (transformed ρ U).matrix = ((N.complementary.tensor (KrausChannel.unitaryChannel V)).map X).submatrix
      (groupBK b n L) (groupBK b n L) := by
    rw [key_action]
    simp only [transformed, hρ, factor_gate V U hV, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv]
  rw [h]
  congr 1

end Noncomputability.Sharing
end
end

/- Noncomputability.DataKey -/
section
/-!
# The joint data and key state before encoding

The input to the entire block can be entangled with the key register.
Applying Stinespring to the input alone leaves a pure state on E, the
data words and the keys. Discarding E therefore gives precisely the
entropy of the original channel on the input marginal.
-/

noncomputable section
namespace Noncomputability.Sharing

open Nonadditivity Entropy Channels QIT

variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [Fintype K]

section Reference
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D]

/-- A channel on the second register disappears after that register is
traced out. The input matrix need not be a tensor product. -/
theorem partialTraceB_tensor_map (N : KrausChannel I E K) {H : Type} [Fintype H]
    (R : KrausChannel A D H) (X : CMatrix (I × A)) :
    QIT.partialTraceB ((N.tensor R).map X) = N.map (QIT.partialTraceB X) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    rw [KrausChannel.map_zero, show QIT.partialTraceB (0 : CMatrix (I × A)) = 0 from
      Matrix.ext fun i j ↦ by simp [QIT.partialTraceB], KrausChannel.map_zero]
    ext i j
    simp [QIT.partialTraceB]
  | h_add X Y hX hY =>
    rw [KrausChannel.map_add, QIT.partialTraceB_add, QIT.partialTraceB_add,
      KrausChannel.map_add, hX, hY]
  | h_std_basis i j x =>
    obtain ⟨a,b⟩ := i
    obtain ⟨a',b'⟩ := j
    rw [← mul_one x, ← Matrix.single_kronecker_single, KrausChannel.tensor_map]
    let U := Matrix.single a a' x
    let V := Matrix.single b b' (1 : ℂ)
    change QIT.partialTraceB (Matrix.kronecker (N.map U) (R.map V)) =
      N.map (QIT.partialTraceB (Matrix.kronecker U V))
    rw [QIT.partialTraceB_kronecker (N.map U) (R.map V), QIT.partialTraceB_kronecker U V,
      KrausChannel.trace_map]
    exact (N.map_smul V.trace U).symm

variable (N : KrausChannel I E D) (A : Type) [Fintype A] [DecidableEq A]

/-- Keep the Stinespring environment of N and a reference A, tracing out E. -/
def dataChannel : KrausChannel (I × A) (D × A) E :=
  discardFirst ((N.stinespringChannel.tensor (KrausChannel.identity (ι := A))).reindex
    (Equiv.refl _) (Equiv.prodAssoc E D A))

theorem dataChannel_map (X : CMatrix (I × A)) :
    (dataChannel N A).map X =
      (N.complementary.tensor (KrausChannel.identity (ι := A))).map X := by
  simp only [KrausChannel.map, Fintype.sum_prod_type, Fintype.sum_unique]
  rfl

/-- The other marginal is N applied to the original input marginal. -/
theorem dataChannel_complementary (X : CMatrix (I × A)) :
    (dataChannel N A).complementary.map X = N.map (QIT.partialTraceB X) := by
  let M := N.stinespringChannel.tensor (KrausChannel.identity (ι := A))
  have hM : (M.reindex (Equiv.refl _) (Equiv.prodAssoc E D A)).map X =
      Matrix.reindex (Equiv.prodAssoc E D A) (Equiv.prodAssoc E D A) (M.map X) :=
    M.reindex_map (Equiv.refl _) (Equiv.prodAssoc E D A) X
  rw [dataChannel, discardFirst_complementary, hM]
  apply Matrix.ext
  intro i j
  refine Eq.trans ?_ (N.stinespring_partialTrace_environment (QIT.partialTraceB X) i j)
  rw [← partialTraceB_tensor_map N.stinespringChannel (KrausChannel.identity (ι := A)) X]
  change (∑ z : D × A, M.map X ((i,z.1),z.2) ((j,z.1),z.2)) =
    ∑ d : D, ∑ a : A, M.map X ((i,d),a) ((j,d),a)
  rw [Fintype.sum_prod_type]

end Reference

variable {b n L : ℕ} (T : KrausChannel I E K) (embed : K ↪ Words b n)
  (v : I × Keys b n L → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)

/-- Group the data word and key of each site into one local register. -/
def dataKey : QIT.State (Fin n → Word b × Key b L) :=
  (FlagEntropy.toState ((dataChannel (padEnvironment T embed) (Keys b n L)).output
    (pureState v hv))).reindex
      (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Word b) (fun _ ↦ Key b L)).symm

theorem dataKey_matrix :
    (dataKey T embed v hv).matrix =
      let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Word b) (fun _ ↦ Key b L)
      (((padEnvironment T embed).complementary.tensor
        (KrausChannel.unitaryChannel (1 : unitary (CMatrix (Keys b n L))))).map
          (pureState v hv).matrix).submatrix e e := by
  rw [dataKey, QIT.State.reindex_matrix]
  unfold FlagEntropy.toState
  dsimp only
  rw [KrausChannel.output_matrix, dataChannel_map]
  rfl

theorem dataKey_entry (x y : Fin n → Word b × Key b L) :
    (dataKey T embed v hv).matrix x y =
      ((padEnvironment T embed).complementary.tensor
        (KrausChannel.unitaryChannel (1 : unitary (CMatrix (Keys b n L))))).map
          (pureState v hv).matrix
            ((fun t ↦ (x t).1), fun t ↦ (x t).2)
            ((fun t ↦ (y t).1), fun t ↦ (y t).2) := by
  rw [dataKey_matrix]
  rfl

variable [DecidableEq E]

/-- Exact equality before minimizing. The two entropy libraries use
bits and nats respectively. -/
theorem dataKey_entropy :
    (dataKey T embed v hv).vonNeumann * Real.log 2 =
      (T.output (Purity.density (FlagEntropy.toState (pureState v hv)).marginalA)).vonNeumann := by
  rw [dataKey, QIT.State.vonNeumann_reindex, FlagEntropy.toState_entropy,
    KrausChannel.pure_output_complementary_entropy_eq]
  congr 1
  apply DensityMatrix.ext
  rw [KrausChannel.output_matrix, dataChannel_complementary, padEnvironment_map]
  rfl

/-- Uniform in the pure vector of the whole block and the size of the key. -/
theorem dataKey_entropy_le :
    T.minimumEntropy / Real.log 2 ≤ (dataKey T embed v hv).vonNeumann := by
  rw [div_le_iff₀ (Real.log_pos one_lt_two), dataKey_entropy]
  exact StateEnsembles.minimumEntropy_le (outputs := T.outputs) ⟨_, rfl⟩

end Noncomputability.Sharing
end
end

/- Noncomputability.FlagPower -/
section
/-! # The flags of the tensor power of a single sharing channel

Each use has an independent uniform omission and a local gate chosen
from the same finite law. The equivalence below splits the flags of the
actual Kraus tensor power into the two strings used by cyclic averaging.
-/
noncomputable section
namespace Noncomputability.Sharing

open Nonadditivity RegularizedHolevo Cyclic Finset
open scoped Matrix
set_option synthInstance.maxSize 4096

variable {b n L k : ℕ} {K : Type}

/-- The law of a string of independent choices. -/
def FlagLaw.block {F : Type} [Fintype F] (p : FlagLaw F) (n : ℕ) : FlagLaw (Fin n → F) where
  weight := Purity.productLaw (fun _ => p.weight)
  nonneg u := prod_nonneg (fun i _ => p.nonneg (u i))
  sum_one := by
    simpa [Purity.productLaw, p.sum_one] using
      (Fintype.prod_sum (fun _ : Fin n => p.weight)).symm

/-- A uniform omission and an independent single-use gate choice. -/
def jointFlags (L : ℕ) (p : FlagLaw (Fin k)) : FlagLaw (Fin (2*L+1) × Fin k) where
  weight f := p.weight f.2 / Fintype.card (Fin (2*L+1))
  nonneg f := div_nonneg (p.nonneg _) (by positivity)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_div, p.sum_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact div_self (show (Fintype.card (Fin (2*L+1)) : ℝ) ≠ 0 by positivity)

/-- Evaluate a one-use string in its sole coordinate. -/
def oneCoordinate (A : Type) : (Fin 1 → A) ≃ A where
  toFun x := x 0
  invFun x _ := x
  left_inv x := funext fun i => congrArg x (Subsingleton.elim 0 i)
  right_inv _ := rfl

/-- A local gate on the key, in one-use recipe coordinates. -/
def singleGate (U : LocalGate b L) : KeyUnitary b 1 L :=
  ⟨U.val.submatrix (oneCoordinate _) (oneCoordinate _), by
    rw [Unitary.mem_iff]
    have h := Unitary.mem_iff.mp U.property
    simp only [Matrix.star_eq_conjTranspose] at h ⊢
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, h.1, h.2, Matrix.submatrix_one_equiv]
    exact ⟨rfl,rfl⟩⟩

@[simp] theorem singleGate_apply (U : LocalGate b L) (x y : Keys b 1 L) :
    (singleGate U).val x y = U.val (x 0) (y 0) := rfl

/-- One fixed single-use implementation, independent of block length. -/
def singleRecipe (embed : K ↪ Words b 1) (p : FlagLaw (Fin k)) (U : Fin k → LocalGate b L) :
    Recipe b 1 L (Fin (2*L+1) × Fin k) K where
  law := jointFlags L p
  embed := embed
  omitAt f _ := f.1
  unitaryAt f := singleGate (U f.2)

/-- Group coordinates of a nonempty string in the same left-associated
order as the positive Kraus tensor power. -/
def tensorCoordinates (A : Type) : (r : ℕ) → (Fin (r+1) → A) ≃ PositiveTensorIndex A r
  | 0 => oneCoordinate A
  | r+1 =>
      ((Fin.snocEquiv (fun _ : Fin (r+1+1) => A)).symm.trans (Equiv.prodComm _ _)).trans
        ((tensorCoordinates A r).prodCongr (Equiv.refl _))

/-- Pair the omitted positions with the gate indices in each use. -/
def flagIndices (L k r : ℕ) :
    Omission (r+1) L × (Fin (r+1) → Fin k) ≃
      PositiveTensorIndex (Fin (2*L+1) × Fin k) r :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm.trans (tensorCoordinates _ r)

section ArbitraryRecipe
variable {F : Type} [Fintype F] (s : Recipe b 1 L F K)

private theorem tensor_weight (r : ℕ) (f : Fin (r+1) → F) :
    (s.power r).law.weight (tensorCoordinates F r f) = ∏ i, s.law.weight (f i) := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_one]
    rfl
  | succ r ih =>
    change (s.power r).law.weight (tensorCoordinates F r (fun i => f i.castSucc)) *
      s.law.weight (f (Fin.last _)) = _
    rw [Fin.prod_univ_castSucc, ih]

private theorem tensor_omitAt (r : ℕ) (f : Fin (r+1) → F) :
    (s.power r).omitAt (tensorCoordinates F r f) = fun i => s.omitAt (f i) 0 := by
  induction r with
  | zero =>
    funext i
    rw [show i = 0 by omega]
    rfl
  | succ r ih =>
    change Fin.append ((s.power r).omitAt (tensorCoordinates F r (fun i => f i.castSucc)))
      (s.omitAt (f (Fin.last _))) = _
    rw [ih]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right, Subsingleton.elim j 0]
      rfl

private theorem split_last {A : Type} (x : Fin (n+1) → A) :
    Fin.append (fun i : Fin n => x i.castSucc) (fun _ : Fin 1 => x (Fin.last _)) = x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right, Subsingleton.elim j 0]
    rfl

private theorem tensor_unitaryAt (r : ℕ) (f : Fin (r+1) → F) (x y : Keys b (r+1) L) :
    ((s.power r).unitaryAt (tensorCoordinates F r f)).val x y =
      ∏ i, (s.unitaryAt (f i)).val (fun _ => x i) (fun _ => y i) := by
  induction r with
  | zero =>
    rw [Fin.prod_univ_one]
    change (s.unitaryAt (f 0)).val x y = _
    rw [show (fun _ : Fin 1 => x 0) = x from (oneCoordinate _).left_inv x,
      show (fun _ : Fin 1 => y 0) = y from (oneCoordinate _).left_inv y]
  | succ r ih =>
    change (appendUnitary ((s.power r).unitaryAt (tensorCoordinates F r
      (fun i => f i.castSucc))) (s.unitaryAt (f (Fin.last _)))).val x y = _
    rw [Fin.prod_univ_castSucc]
    conv_lhs => rw [← split_last x, ← split_last y, appendUnitary_apply, ih]

end ArbitraryRecipe

variable (embed : K ↪ Words b 1) (p : FlagLaw (Fin k)) (U : Fin k → LocalGate b L)
  (r : ℕ) (j : Omission (r+1) L) (u : Fin (r+1) → Fin k)

/-- The environment padding of the power applies the same one-use
embedding to every coordinate. -/
theorem power_embed (x : Fin (r+1) → K) :
    ((singleRecipe embed p U).power r).embed (tensorCoordinates K r x) =
      fun i => embed (x i) 0 := by
  induction r with
  | zero =>
    funext i
    rw [show i = 0 by omega]
    rfl
  | succ r ih =>
    change Fin.append (((singleRecipe embed p U).power r).embed
      (tensorCoordinates K r (fun i => x i.castSucc))) (embed (x (Fin.last _))) = _
    rw [ih]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right, Subsingleton.elim j 0]
      rfl

theorem power_weight :
    ((singleRecipe embed p U).power r).law.weight (flagIndices L k r (j,u)) =
      Purity.productLaw (fun _ => p.weight) u / Fintype.card (Omission (r+1) L) := by
  have h := tensor_weight (singleRecipe embed p U) r (fun i => (j i,u i))
  simpa [singleRecipe, jointFlags, Omission, Purity.productLaw, prod_div_distrib] using! h

theorem power_omitAt :
    ((singleRecipe embed p U).power r).omitAt (flagIndices L k r (j,u)) = j :=
  tensor_omitAt (singleRecipe embed p U) r (fun i => (j i,u i))

theorem power_unitaryAt :
    (((singleRecipe embed p U).power r).unitaryAt (flagIndices L k r (j,u))).val =
      Moment.blockTensor (fun i => (U (u i)).val) := by
  ext x y : 1
  exact tensor_unitaryAt (singleRecipe embed p U) r (fun i => (j i,u i)) x y

end Noncomputability.Sharing
end
end


