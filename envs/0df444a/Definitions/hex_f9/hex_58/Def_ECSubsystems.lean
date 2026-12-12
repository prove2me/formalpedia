-- Prove2me | Definitions.hex_f9.hex_58.Def_ECSubsystems
-- name    : ECSubsystems
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:24:13.726128+00:00
-- url     : https://prove2.me/theorems/f9585bcb-9b80-5be3-90ad-b317c03d2419
-- title:
--   Subsystem entropies and Pauli averages
-- statement:
--   Averaging over a Pauli subspace erases the corresponding observables. Entropy inequalities for two commuting averages compare the entropy of retained subsystems with that of the classical measurement outcomes. The comparison also uses equality of the marginal entropies of a pure bipartite state.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Appendix A.2–A.3, pp. 13–17.

import Definitions.hex_6f.hex_e7.Def_ECBase05
import Definitions.hex_c0.hex_5a.Def_ECSelections

-- EntanglementCost.Binary.Resolution
/-! A projective measurement and the entropy of its unread outcome. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels Finset
open scoped Matrix ComplexOrder
variable {I d e : Type} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e]

structure Resolution (I d : Type) [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d] where
  E : I → Matrix d d ℂ
  adj : ∀ i, (E i)ᴴ = E i
  orth : ∀ i j, E i * E j = if i = j then E i else 0
  total : ∑ i, E i = 1

theorem iso_entropy (V : Matrix e d ℂ) (iso : Vᴴ * V = 1) (ρ : DensityMatrix d) :
    ((KrausChannel.isometryChannel V iso).output ρ).vonNeumann = ρ.vonNeumann := by
  let A := V * Affinity.root ρ
  let σ := (KrausChannel.isometryChannel V iso).output ρ
  have left : σ.matrix = A * Aᴴ := by
    simp only [σ,KrausChannel.output_matrix,KrausChannel.map,KrausChannel.isometryChannel,
      Fintype.sum_unique,A,Matrix.conjTranspose_mul,(Affinity.root_psd ρ).isHermitian.eq]
    rw [← Matrix.mul_assoc,Matrix.mul_assoc V (Affinity.root ρ),Affinity.root_sq]
  have right : Aᴴ * A = ρ.matrix := by
    rw [show A = V * Affinity.root ρ from rfl,Matrix.conjTranspose_mul,
      (Affinity.root_psd ρ).isHermitian.eq,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,iso,
      Matrix.one_mul,Affinity.root_sq]
  have ht : (A*Aᴴ).trace = 1 := left ▸ σ.normalized
  have l : σ = bipartiteLeft A ht := DensityMatrix.ext left
  have r : bipartiteRight A ht = ρ := DensityMatrix.ext right
  exact (congrArg DensityMatrix.vonNeumann l).trans ((bipartite_entropy_eq A ht).trans
    (congrArg DensityMatrix.vonNeumann r))

namespace Resolution
variable (M : Resolution I d)

def forget : KrausChannel d d I where
  kraus := M.E
  complete := by simp only [M.adj,M.orth,if_true,M.total]

def copy : Matrix (I × d) d ℂ := Matrix.of fun x y => M.E x.1 x.2 y

theorem iso : M.copyᴴ * M.copy = 1 := by
  ext x y
  simpa only [copy,forget,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    Matrix.sum_apply,Fintype.sum_prod_type] using
    congrArg (fun X : Matrix d d ℂ => X x y) M.forget.complete

theorem entropy_split (ρ : DensityMatrix d) (p : I → ℝ) (nonneg : ∀ i, 0 ≤ p i)
    (total : ∑ i, p i = 1) (s : I → DensityMatrix d)
    (parts : ∀ i, M.E i * ρ.matrix * M.E i = (p i:ℂ) • (s i).matrix) :
    (M.forget.output ρ).vonNeumann = shannon p + ∑ i, p i * (s i).vonNeumann := by
  rw [← iso_entropy M.copy M.iso]
  have entry (i j : I) (x y : d) :
      ((KrausChannel.isometryChannel M.copy M.iso).output (M.forget.output ρ)).matrix (i,x) (j,y) =
        (M.E i * (M.forget.output ρ).matrix * (M.E j)ᴴ) x y := by
    simp only [KrausChannel.output_matrix,KrausChannel.map,KrausChannel.isometryChannel,
      Fintype.sum_unique,copy,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]
  have row (i : I) : M.E i * (M.forget.output ρ).matrix = M.E i * ρ.matrix * M.E i := by
    rw [KrausChannel.output_matrix,KrausChannel.map,Matrix.mul_sum,sum_eq_single i]
    · simp only [forget,M.adj,← Matrix.mul_assoc,M.orth,if_true]
    · intro j _ h
      simp only [forget,← Matrix.mul_assoc,M.orth,if_neg h.symm,Matrix.zero_mul]
    · simp
  apply FlagEntropy.entropy_of_flags p nonneg total s
  · intro i x y
    rw [entry,row,M.adj,Matrix.mul_assoc _ (M.E i),M.orth,if_pos rfl,parts]
    rfl
  · intro i j h x y
    rw [entry,row,M.adj,Matrix.mul_assoc _ (M.E i),M.orth,if_neg h,Matrix.mul_zero]
    rfl

end Resolution
end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Probabilities
/-! Born probabilities and pure conditional states for projective measurements. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels Finset
open scoped Matrix ComplexOrder
variable {I d : Type} [Fintype I] [DecidableEq I] [Fintype d] [DecidableEq d]

theorem zero_of_pure {ρ : DensityMatrix d} (pure : IsPure ρ) : ρ.vonNeumann = 0 := by
  obtain ⟨v,hv⟩ := pure
  have h := ρ.normalized
  rw [hv,Matrix.trace_vecMulVec] at h
  have norm : ∑ i, Complex.normSq (v i) = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one,← h]
    simp only [dotProduct,Pi.star_apply,Complex.star_def,Complex.mul_conj]
  exact (congrArg DensityMatrix.vonNeumann
    (show ρ = pureState v norm from DensityMatrix.ext hv)).trans (pureState_entropy_zero _ _)

private theorem normalize {ρ : DensityMatrix d} (pure : IsPure ρ) (v : d → ℂ) :
    ∃ (s : ℝ) (τ : DensityMatrix d), 0 ≤ s ∧ IsPure τ ∧
      (s : ℂ) • τ.matrix = Matrix.vecMulVec v (star v) := by
  let s := ∑ i, Complex.normSq (v i)
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  rcases hs.eq_or_lt with hz | h
  · have hv : v = 0 := by
      funext i
      exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => Complex.normSq_nonneg (v j))).mp hz.symm i (Finset.mem_univ _))
    exact ⟨0,ρ,le_rfl,pure,by simp [hv]⟩
  let r := Real.sqrt s⁻¹
  let w := (r : ℂ) • v
  have hr : r * r = s⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hs)
  have hw : ∑ i, Complex.normSq (w i) = 1 := by
    simp only [w, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal,
      hr, ← Finset.mul_sum]
    exact inv_mul_cancel₀ h.ne'
  refine ⟨s,pureState w hw,hs,⟨_,rfl⟩,?_⟩
  have ht : (s:ℂ) * r * r = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_assoc, hr, mul_inv_cancel₀ h.ne',
      Complex.ofReal_one]
  ext i j
  simp only [pureState, w, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def, Complex.conj_ofReal]
  linear_combination (v i * (starRingEnd ℂ) (v j)) * ht

namespace Resolution
variable (M : Resolution I d) (ρ : DensityMatrix d)

def probability (i : I) : ℝ := (M.E i * ρ.matrix * M.E i).trace.re

theorem probabilities : ∑ i, M.probability ρ i = 1 := by
  have h := (M.forget.output ρ).normalized
  rw [KrausChannel.output_matrix,KrausChannel.map,Matrix.trace_sum] at h
  simpa only [probability,forget,M.adj,Complex.re_sum,Complex.one_re] using congrArg Complex.re h

theorem posterior (pure : IsPure ρ) (i : I) :
    ∃ τ : DensityMatrix d, 0 ≤ M.probability ρ i ∧ IsPure τ ∧
      M.E i * ρ.matrix * M.E i = (M.probability ρ i:ℂ) • τ.matrix := by
  obtain ⟨v,hv⟩ := pure
  obtain ⟨s,τ,hs,ht,eq⟩ := normalize (ρ:=ρ) ⟨v,hv⟩ (M.E i *ᵥ v)
  have he : M.E i * ρ.matrix * M.E i = (s:ℂ) • τ.matrix := by
    rw [eq,hv,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec,M.adj]
  have hp : M.probability ρ i = s := by
    rw [probability,he,Matrix.trace_smul,τ.normalized,smul_eq_mul,mul_one,Complex.ofReal_re]
  rw [hp]
  exact ⟨τ,hs,ht,he⟩

theorem entropy_of_pure (pure : IsPure ρ) :
    (M.forget.output ρ).vonNeumann = shannon (M.probability ρ) := by
  choose s hs hpur eq using M.posterior ρ pure
  rw [M.entropy_split ρ _ hs (M.probabilities ρ) s eq]
  simp only [fun i => zero_of_pure (hpur i),mul_zero,sum_const_zero,add_zero]

end Resolution
end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Erasure
/-!
# Averaging over a Pauli subspace

The channel deletes the Pauli coefficients outside the orthogonal
complement of the subspace. Two successive averages are consequently
the single average over the sum, even for intersecting subspaces.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Nonadditivity Channels Entropy Finset
open scoped Classical Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] {B : LinearMap.BilinForm K V}

omit [DecidableEq V] in
theorem sign_mean (f : V →ₗ[K] K) :
    (∑ x, sign (f x)) / (Fintype.card V:ℂ) = if ∀ x, f x = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h,sign_zero]
  · push Not at h
    obtain ⟨v,hv⟩ := h
    have eq := Equiv.sum_comp (Equiv.addRight v) (fun x => sign (f x))
    simp only [Equiv.coe_addRight,map_add,sign_add,show sign (f v) = -1 from if_neg hv,
      mul_neg_one,sum_neg_distrib] at eq
    have zero : (∑ x, sign (f x)) = 0 := by
      exact CharZero.neg_eq_self_iff.mp eq
    rw [zero,zero_div]

namespace Paulis
variable (P : Paulis B d)
def operators (S : Submodule K V) (x : S) : unitary (Matrix d d ℂ) :=
  ⟨P.W x.val,P.unit x.val⟩

def average (S : Submodule K V) := KrausChannel.uniformUnitary (P.operators S)

theorem action (u v : V) :
    P.W u * P.W v * (P.W u)ᴴ = sign (B v u) • P.W v := by
  rw [P.comm v u,← Matrix.star_eq_conjTranspose]
  split_ifs with h
  · rw [Matrix.mul_assoc,(P.unit u).2,Matrix.mul_one,h,sign_zero,one_smul]
  · rw [neg_mul,Matrix.mul_assoc,(P.unit u).2,Matrix.mul_one,sign,if_neg h,neg_one_smul]

theorem average_basis (S : Submodule K V) (v : V) :
    (P.average S).map (P.W v) = if S ≤ LinearMap.ker (B v) then P.W v else 0 := by
  let f : S →ₗ[K] K := (B v).comp S.subtype
  have equiv : (∀ x, f x = 0) ↔ S ≤ LinearMap.ker (B v) :=
    ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x.property⟩
  have h := sign_mean f
  simp only [equiv] at h
  simp only [average,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,operators,
    P.action,smul_smul,← sum_smul,← sum_div,one_div,Complex.ofReal_inv,
    Complex.ofReal_natCast,← div_eq_inv_mul]
  change ((∑ x, sign (f x)) / (Fintype.card S:ℂ)) • P.W v = _
  rw [h]
  split <;> simp

theorem average_sup [Nonempty d] (S T : Submodule K V) (ρ : DensityMatrix d) :
    (P.average S).output ((P.average T).output ρ) = (P.average (S ⊔ T)).output ρ := by
  let F := (P.average S).linearMap.comp (P.average T).linearMap
  let G := (P.average (S ⊔ T)).linearMap
  have eq : F = G := by
    apply LinearMap.ext
    intro X
    have mem : X ∈ Submodule.span ℂ (Set.range P.W) := by rw [P.spans]; exact Submodule.mem_top
    induction mem using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨v,rfl⟩ := hy
      change (P.average S).map ((P.average T).map (P.W v)) = (P.average (S ⊔ T)).map (P.W v)
      rw [P.average_basis,P.average_basis,sup_le_iff]
      split
      · rw [P.average_basis]; split_ifs <;> grind
      · change (P.average S).linearMap 0 = _
        rw [map_zero]; split <;> grind
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
    | smul _ _ _ hx => rw [map_smul,map_smul,hx]
  exact DensityMatrix.ext (DFunLike.congr_fun eq ρ.matrix)

end Paulis
end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Subsystem
/-!
# Entropy on the lattice of binary subspaces

The normalization subtracts half the dimension in bits. For a tensor
factor and a pure input this is the ordinary entropy of the factor.
Submodularity follows from strong subadditivity for commuting averages.
-/
noncomputable section
namespace EntanglementCost.Binary.Paulis
open Module Nonadditivity Entropy EntropyTwirl
open scoped Classical Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] {B : LinearMap.BilinForm K V} (P : Paulis B d)

def entropy (ρ : DensityMatrix d) (S : Submodule K V) :=
  ((P.average S).output ρ).vonNeumann / Real.log 2 - finrank K S / (2:ℝ)

private theorem compose (A C : unitary (Matrix d d ℂ)) (ρ : DensityMatrix d) :
    ((ρ.unitaryConjugate A).unitaryConjugate C).matrix =
      (C.val * A.val) * ρ.matrix * (C.val * A.val)ᴴ := by
  simp only [DensityMatrix.unitaryConjugate,← Matrix.star_eq_conjTranspose,
    star_mul,Matrix.mul_assoc]

theorem commute (S T : Submodule K V) (x : S) (y : T) (ρ : DensityMatrix d) :
    (ρ.unitaryConjugate (P.operators S x)).unitaryConjugate (P.operators T y) =
    (ρ.unitaryConjugate (P.operators T y)).unitaryConjugate (P.operators S x) := by
  apply DensityMatrix.ext
  rw [compose,compose]
  simp only [operators]
  rw [P.comm x.val y.val]
  split <;> simp

theorem submodular [Nonempty d] (ρ : DensityMatrix d) (S T : Submodule K V) :
    P.entropy ρ (S ⊔ T) + P.entropy ρ (S ⊓ T) ≤ P.entropy ρ S + P.entropy ρ T := by
  have h := commutingTwirlEntropy (P.operators S) (P.operators T) (P.commute S T)
    ((P.average (S ⊓ T)).output ρ)
  change ((P.average (S ⊓ T)).output ρ).vonNeumann +
    ((P.average S).output ((P.average T).output ((P.average (S ⊓ T)).output ρ))).vonNeumann ≤
    ((P.average S).output ((P.average (S ⊓ T)).output ρ)).vonNeumann +
    ((P.average T).output ((P.average (S ⊓ T)).output ρ)).vonNeumann at h
  rw [P.average_sup T (S ⊓ T),sup_eq_left.mpr inf_le_right,P.average_sup,
    P.average_sup S (S ⊓ T),sup_eq_left.mpr (inf_le_left : S ⊓ T ≤ S)] at h
  have dim : (finrank K (S ⊔ T : Submodule K V):ℝ) + finrank K (S ⊓ T : Submodule K V) =
      finrank K S + (finrank K T:ℝ) := by exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq S T
  have e := div_le_div_of_nonneg_right h (Real.log_pos one_lt_two).le
  rw [add_div,add_div] at e
  unfold entropy
  linarith only [dim,e]

end EntanglementCost.Binary.Paulis

end

-- EntanglementCost.Binary.GraphEntropy
/-!
# The displacement estimate from submodularity

Here G is the retained graph, D the original targets, W the commuting
control parities, R the retained controls outside the graph sites and
L all registers outside the measured controls. The proof compares the
two extensions of D + R by W and by G.
-/
noncomputable section
namespace EntanglementCost.Binary.Paulis
open Module Nonadditivity Entropy
open scoped Classical Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {B : LinearMap.BilinForm K V} (P : Paulis B d)

theorem graph_bound (ρ : DensityMatrix d) (G D W R L : Submodule K V)
    (shared : (G ⊔ R) ⊓ (D ⊔ R) = R)
    (sum : (G ⊔ R) ⊔ (D ⊔ R) = W ⊔ (D ⊔ R))
    (outside : D ⊔ R ≤ L) (disj : Disjoint W L)
    (classicalW : P.entropy ρ W ≤ P.entropy ρ (W ⊔ L)) :
    P.entropy ρ W ≤ P.entropy ρ (G ⊔ R) - P.entropy ρ R + P.entropy ρ L := by
  have h := P.submodular ρ (G ⊔ R) (D ⊔ R)
  rw [shared,sum] at h
  have k := P.submodular ρ (W ⊔ (D ⊔ R)) L
  have cap : (W ⊔ (D ⊔ R)) ⊓ L = D ⊔ R := by
    rw [sup_comm W,sup_inf_assoc_of_le _ outside,disj.eq_bot,sup_bot_eq]
  rw [cap,sup_assoc,sup_eq_right.mpr outside] at k
  linarith only [h,k,classicalW]

theorem measure_bound (ρ : DensityMatrix d) (X Y R T : Submodule K V)
    (left : X ≤ R) (right : Y ≤ T) (disj : Disjoint R T) :
    P.entropy ρ X + P.entropy ρ Y - P.entropy ρ (X ⊔ Y) ≤
      P.entropy ρ R + P.entropy ρ T - P.entropy ρ (R ⊔ T) := by
  have h := P.submodular ρ (X ⊔ Y) R
  have k := P.submodular ρ (R ⊔ Y) T
  have xy : (X ⊔ Y) ⊓ R = X := by
    rw [sup_inf_assoc_of_le _ left,(disj.symm.mono_left right).eq_bot,sup_bot_eq]
  have ry : (R ⊔ Y) ⊓ T = Y := by
    rw [sup_comm R,sup_inf_assoc_of_le _ right,disj.eq_bot,sup_bot_eq]
  rw [xy,sup_right_comm,sup_eq_right.mpr left] at h
  rw [ry,sup_assoc,sup_eq_right.mpr right] at k
  linarith only [h,k]

end EntanglementCost.Binary.Paulis

end

-- EntanglementCost.Binary.OrbitPurity
/-! Purity of the orbit average and the subspace uncertainty bound. -/
noncomputable section
namespace EntanglementCost.Binary.Paulis
open Module Nonadditivity Channels Entropy Finset
open scoped Classical Matrix ComplexOrder
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] {B : LinearMap.BilinForm K V} (P : Paulis B d)

theorem average_commutes [Nonempty d] (S : Submodule K V) (x : S) (X : Matrix d d ℂ) :
    (P.average S).map X * P.W x.val = P.W x.val * (P.average S).map X := by
  have mem : X ∈ Submodule.span ℂ (Set.range P.W) := by rw [P.spans]; exact Submodule.mem_top
  induction mem using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨v,rfl⟩ := hy
    rw [P.average_basis]
    split
    · rename_i h
      have he : B v x.val = 0 := h x.property
      rw [P.comm v x.val,if_pos he]
    · simp
  | zero => simp
  | add _ _ _ _ ha hb => rw [KrausChannel.map_add,Matrix.add_mul,Matrix.mul_add,ha,hb]
  | smul _ _ _ h => rw [KrausChannel.map_smul,Matrix.smul_mul,Matrix.mul_smul,h]

theorem trace_average (S : Submodule K V) (X Y : Matrix d d ℂ)
    (h : ∀ x : S, X * P.W x.val = P.W x.val * X) :
    (X * (P.average S).map Y).trace = (X * Y).trace := by
  have each (x : S) : (X * (P.W x.val * Y * (P.W x.val)ᴴ)).trace = (X * Y).trace := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.mul_assoc (P.W x.val),
      Matrix.trace_mul_cycle,← Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,
      (P.unit x.val).1,Matrix.one_mul]
  simp only [average,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,operators,
    Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,each]
  simp [Fintype.card_ne_zero]

private theorem rank_one (ρ : DensityMatrix d) (pure : IsPure ρ) (W : Matrix d d ℂ) :
    (ρ.matrix * (W * ρ.matrix * Wᴴ)).trace = (Complex.normSq (ρ.matrix * W).trace:ℂ) := by
  have he : ρ.matrix * W * ρ.matrix = (ρ.matrix * W).trace • ρ.matrix := by
    obtain ⟨v,hv⟩ := pure
    rw [hv,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec,
      dotProduct_comm v,Matrix.vecMulVec_smul]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    ← Complex.mul_conj,← Complex.star_def,← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul,ρ.positive.isHermitian.eq,Matrix.trace_mul_comm Wᴴ]

theorem average_purity [Nonempty d] (S : Submodule K V) (ρ : DensityMatrix d) (pure : IsPure ρ) :
    Fintype.card S * ((P.average S).output ρ).purity =
      ∑ x : S, Complex.normSq (ρ.matrix * P.W x.val).trace := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,← DensityMatrix.trace_square_eq_purity,
    KrausChannel.output_matrix,P.trace_average _ _ _ (fun x => P.average_commutes S x ρ.matrix),
    Matrix.trace_mul_comm]
  simp only [average,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,operators,
    Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
    rank_one ρ pure,← mul_sum,Complex.ofReal_sum,Complex.ofReal_natCast,Complex.ofReal_div,
    Complex.ofReal_one]
  field_simp

end EntanglementCost.Binary.Paulis

end

-- EntanglementCost.Binary.RankEntropy
/-! A rank uncertainty principle for binary Pauli averages. -/
noncomputable section
namespace EntanglementCost.Binary.Paulis
open Module Nonadditivity Entropy Finset
open scoped Classical Matrix
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {B : LinearMap.BilinForm K V} (P : Paulis B d)

theorem lower (alt : B.IsAlt) (S : Submodule K V) (ρ : DensityMatrix d) (pure : IsPure ρ) :
    -(finrank K (LinearMap.ker (B.restrict S).flip):ℝ)/2 ≤ P.entropy ρ S := by
  let a := finrank K S
  let r := finrank K (LinearMap.ker (B.restrict S).flip)
  let σ := (P.average S).output ρ
  have mass : Fintype.card S * σ.purity ≤ Real.sqrt ((Fintype.card S:ℝ) * radCard B S) := by
    have hr : radCard B S = (univ.filter (fun z : S => ∀ x : S, B x.val z.val = 0)).card := by
      rw [radCard,Nat.card_eq_fintype_card,Fintype.card_subtype (fun z : S => ∀ x : S, B x.val z.val = 0)]
    unfold σ
    rw [hr,P.average_purity _ _ pure]
    exact pauli_mass (B.restrict S) (fun x => alt x.val) (fun x : S => P.W x.val)
      (fun x => P.unit x.val) P.zero (fun x y => P.mul x.val y.val)
      (fun x y => P.comm x.val y.val) ρ
  have dim : Fintype.card S = 2^a := by
    rw [Module.card_eq_pow_finrank (K:=K)]
    simp [a,K,ZMod.card]
  rw [dim,radical_power] at mass
  push_cast at mass
  have h := Real.log_le_log (mul_pos (pow_pos (by norm_num) _) σ.purity_pos) mass
  rw [Real.log_mul (by positivity) σ.purity_pos.ne',Real.log_sqrt (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at h
  change -(r:ℝ)/2 ≤ σ.vonNeumann / Real.log 2 - (a:ℝ)/2
  rw [le_sub_iff_add_le,le_div_iff₀ Scalar.log_two_pos]
  dsimp [r]
  linarith only [h,σ.vonNeumann_ge_neg_log_purity]

theorem rank_uncertainty (alt : B.IsAlt) (S T : Submodule K V) (disj : Disjoint S T)
    (ρ : DensityMatrix d) (pure : IsPure ρ) :
    let dim := finrank K (S ⊔ T : Submodule K V)
    let rad := finrank K (LinearMap.ker (B.restrict (S ⊔ T)).flip)
    ((dim:ℝ) - rad)/2 ≤
      ((P.average S).output ρ).vonNeumann / Real.log 2 +
      ((P.average T).output ρ).vonNeumann / Real.log 2 := by
  intro dim rad
  have h := P.submodular ρ S T
  have l := P.lower alt (S ⊔ T) ρ pure
  have card : (dim:ℝ) = finrank K S + (finrank K T:ℝ) := by
    have he := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [disj.eq_bot,finrank_bot,add_zero] at he
    exact_mod_cast he
  have bot : 0 ≤ P.entropy ρ (S ⊓ T) := by
    rw [disj.eq_bot,entropy,finrank_bot,Nat.cast_zero,zero_div,sub_zero]
    exact div_nonneg (DensityMatrix.vonNeumann_nonneg _) Scalar.log_two_pos.le
  change -(rad:ℝ)/2 ≤ _ at l
  have e : -(rad:ℝ)/2 ≤ P.entropy ρ S + P.entropy ρ T := (le_add_of_le_of_nonneg l bot).trans h
  unfold entropy at e
  linarith only [e,card]

end EntanglementCost.Binary.Paulis

end

-- EntanglementCost.Binary.Characters
/-! Joint eigenspaces labelled by binary characters. -/
noncomputable section
namespace EntanglementCost.Binary.Lift
open Finset Nonadditivity Entropy
open scoped Matrix
variable {V d G : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [AddCommGroup G] [Module K G] [Fintype G] [DecidableEq G]
  {B : LinearMap.BilinForm K V} {P : Paulis B d} {L : G →ₗ[K] V}
  (R : Lift P L) (D : LinearMap.BilinForm K G)

omit [Fintype G] [DecidableEq G] in
theorem selfAdjoint (x : G) : (R.U x)ᴴ = R.U x := by
  have eq : R.U x * R.U x = 1 := by rw [← R.add,elementary,R.zero]
  rw [← Matrix.star_eq_conjTranspose,← mul_one (star _),← eq,← mul_assoc,(R.unit x).1,one_mul]

def projector (x : G) : Matrix d d ℂ :=
  (Fintype.card G:ℂ)⁻¹ • ∑ u, sign (D x u) • R.U u

omit [DecidableEq G] in
theorem adj (x : G) : (R.projector D x)ᴴ = R.projector D x := by
  simp only [projector,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum,star_inv₀,
    star_natCast,sign_star,R.selfAdjoint]

omit [DecidableEq G] in
theorem eigen (x v : G) : R.U v * R.projector D x = sign (D x v) • R.projector D x := by
  have h := Equiv.sum_comp (Equiv.addLeft v) (fun u => sign (D x u) • R.U u)
  rw [projector,Matrix.mul_smul,Matrix.mul_sum,smul_comm (sign _)]
  apply congrArg (fun Z : Matrix d d ℂ => (Fintype.card G:ℂ)⁻¹ • Z)
  conv_rhs => rw [← h,Finset.smul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_addLeft,map_add,R.add,Matrix.mul_smul,smul_smul,
    ← sign_add,← add_assoc,elementary,zero_add]

theorem orth (nd : D.Nondegenerate) (x y : G) :
    R.projector D x * R.projector D y = if x = y then R.projector D x else 0 := by
  have iff : (∀ u, D (x+y) u = 0) ↔ x = y := by
    refine ⟨fun h => ?_,fun h => by simp [h,elementary]⟩
    have e := nd.1 _ h
    exact add_right_cancel (e.trans (elementary y).symm)
  have h := sign_mean (D (x+y))
  rw [if_congr iff rfl rfl] at h
  unfold projector at *
  rw [Matrix.smul_mul,Matrix.sum_mul]
  change (Fintype.card G:ℂ)⁻¹ • ∑ u, (sign (D x u) • R.U u) * R.projector D y = _
  simp only [Matrix.smul_mul,R.eigen,smul_smul,← sign_add,← LinearMap.add_apply,← map_add,
    ← sum_smul,← div_eq_inv_mul]
  rw [h]
  split_ifs with e <;> simp [projector, *]

theorem total (nd : D.Nondegenerate) : ∑ x, R.projector D x = 1 := by
  have h (u : G) : (∑ x, sign (D x u)) / (Fintype.card G:ℂ) = if u = 0 then 1 else 0 := by
    have iff : (∀ x, D.flip u x = 0) ↔ u = 0 :=
      ⟨nd.2 u,fun he => by simp [he]⟩
    exact (sign_mean (D.flip u)).trans (if_congr iff rfl rfl)
  simp only [projector,← smul_sum]
  rw [sum_comm,smul_sum]
  simp only [← sum_smul,smul_smul,← div_eq_inv_mul,h,ite_smul,one_smul,zero_smul,
    sum_ite_eq',mem_univ,if_true,R.zero]

def measurement (nd : D.Nondegenerate) : Resolution G d :=
  ⟨R.projector D,R.adj D,R.orth D nd,R.total D nd⟩

end EntanglementCost.Binary.Lift

end

-- EntanglementCost.Binary.Dephasing
/-! Identifying unread projective measurements with Pauli averages. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Channels Entropy Finset
open scoped Matrix Classical
variable {V d I G : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Fintype I] [DecidableEq I]
  {B : LinearMap.BilinForm K V} {P : Paulis B d} {S : Submodule K V}

structure Resolves (P : Paulis B d) (S : Submodule K V) (M : Resolution I d) : Prop where
  comm : ∀ v : V, S ≤ LinearMap.ker (B v) → ∀ i, M.E i * P.W v = P.W v * M.E i
  scalar : ∀ u ∈ S, ∀ i, ∃ c : ℂ, c ≠ 0 ∧ P.W u * M.E i = c • M.E i ∧ M.E i * P.W u = c • M.E i

namespace Resolves
variable {M : Resolution I d} (R : Resolves P S M)
include R

theorem basis (v : V) : M.forget.map (P.W v) = (P.average S).map (P.W v) := by
  rw [P.average_basis]
  simp only [Resolution.forget,KrausChannel.map,M.adj]
  split_ifs with h
  · simp only [R.comm v h,Matrix.mul_assoc,M.orth,if_true,← Matrix.mul_sum,M.total,Matrix.mul_one]
  · obtain ⟨u,hu,hn⟩ := Set.not_subset.mp (show ¬ (S:Set V) ⊆ LinearMap.ker (B v) from h)
    change B v u ≠ 0 at hn
    refine sum_eq_zero fun i _ => ?_
    obtain ⟨c,hc,left,right⟩ := R.scalar u hu i
    have eq := congrArg (fun Z => M.E i * Z * M.E i) ((P.comm v u).trans (if_neg hn))
    rw [← Matrix.mul_assoc,right,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_neg,neg_mul,
      Matrix.mul_assoc (M.E i) (P.W v * P.W u),Matrix.mul_assoc (P.W v),left,
      Matrix.mul_smul,Matrix.mul_smul,← Matrix.mul_assoc] at eq
    have hz : (2:ℂ) • c • (M.E i * P.W v * M.E i) = 0 := by
      rw [two_smul,← sub_neg_eq_add,sub_eq_zero]
      exact eq
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_left hc

theorem output [Nonempty d] (ρ : DensityMatrix d) :
    M.forget.output ρ = (P.average S).output ρ := by
  have eq : M.forget.linearMap = (P.average S).linearMap := by
    apply LinearMap.ext
    intro X
    have mem : X ∈ Submodule.span ℂ (Set.range P.W) := by rw [P.spans]; exact Submodule.mem_top
    induction mem using Submodule.span_induction with
    | mem Y hy => obtain ⟨v,rfl⟩ := hy; exact R.basis v
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
    | smul _ _ _ hx => rw [map_smul,map_smul,hx]
  exact DensityMatrix.ext (DFunLike.congr_fun eq ρ.matrix)

theorem outcome_entropy [Nonempty d] {ρ : DensityMatrix d} (pure : IsPure ρ) :
    ((P.average S).output ρ).vonNeumann = shannon (M.probability ρ) := by
  rw [← R.output]
  exact M.entropy_of_pure ρ pure

end Resolves

namespace Lift
variable [AddCommGroup G] [Module K G] [Fintype G] [DecidableEq G]
  {L : G →ₗ[K] V} (R : Lift P L) (D : LinearMap.BilinForm K G)

theorem resolves (nd : D.Nondegenerate) :
    Resolves P (LinearMap.range L) (R.measurement D nd) where
  comm v hv x := by
    change R.projector D x * _ = _ * R.projector D x
    rw [projector,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    obtain ⟨c,_,hc⟩ := R.phase u
    have z : B v (L u) = 0 := hv (LinearMap.mem_range_self L u)
    rw [Matrix.smul_mul,Matrix.mul_smul,hc,Matrix.smul_mul,Matrix.mul_smul,P.comm v,if_pos z]
  scalar v hv x := by
    obtain ⟨u,rfl⟩ := hv
    obtain ⟨c,nc,hc⟩ := R.phase u
    have nz : c ≠ 0 := fun h => by simp [h] at nc
    have hs : sign (D x u) ≠ 0 := by unfold sign; split <;> simp
    refine ⟨c⁻¹ * sign (D x u),mul_ne_zero (inv_ne_zero nz) hs,?_,?_⟩
    · have eq := R.eigen D x u
      rw [hc,Matrix.smul_mul] at eq
      rw [mul_smul,← show c • (P.W (L u) * (R.measurement D nd).E x) =
        sign (D x u) • (R.measurement D nd).E x from eq,inv_smul_smul₀ nz]
    · have eq := congrArg Matrix.conjTranspose (R.eigen D x u)
      rw [Matrix.conjTranspose_mul,R.adj,R.selfAdjoint,Matrix.conjTranspose_smul,
        sign_star,R.adj,hc,Matrix.mul_smul] at eq
      change R.projector D x * _ = _ • R.projector D x
      rw [mul_smul,← eq,inv_smul_smul₀ nz]

end Lift
end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Conditioning
/-!
# Conditioning on a commuting family

For a pure input, the entropy increment from adjoining another family
is the mean entropy of its average on the pure posterior states. One
posterior ensemble works for every family commuting with the first.
-/
noncomputable section
namespace EntanglementCost.Binary.Resolves
open Nonadditivity Channels Entropy Finset Module
open scoped Matrix Classical
variable {V d I : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Fintype I] [DecidableEq I]
  {B : LinearMap.BilinForm K V} {P : Paulis B d} {S : Submodule K V} {M : Resolution I d}
  (R : Resolves P S M)
include R

theorem corner (T : Submodule K V) (comm : ∀ v ∈ T, S ≤ LinearMap.ker (B v))
    (X : Matrix d d ℂ) (i : I) :
    M.E i * (P.average T).map X * M.E i = (P.average T).map (M.E i * X * M.E i) := by
  simp only [Paulis.average,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,
    Paulis.operators,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  refine sum_congr rfl fun u _ => ?_
  have e := R.comm u.val (comm u.val u.property) i
  have f := congrArg Matrix.conjTranspose e
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,M.adj] at f
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,e]
  simp only [Matrix.mul_assoc,f]

theorem increments [Nonempty d] {ρ : DensityMatrix d} (pure : IsPure ρ) :
    ∃ τ : I → DensityMatrix d, (∀ i, 0 ≤ M.probability ρ i) ∧ (∀ i, IsPure (τ i)) ∧
      ∀ T : Submodule K V, (∀ v ∈ T, S ≤ LinearMap.ker (B v)) →
        ((P.average (S ⊔ T)).output ρ).vonNeumann - ((P.average S).output ρ).vonNeumann =
        ∑ i, M.probability ρ i * ((P.average T).output (τ i)).vonNeumann := by
  choose τ pos hp parts using M.posterior ρ pure
  refine ⟨τ,pos,hp,fun T comm => ?_⟩
  have eq (i : I) : M.E i * ((P.average T).output ρ).matrix * M.E i =
      (M.probability ρ i:ℂ) • ((P.average T).output (τ i)).matrix := by
    rw [KrausChannel.output_matrix,R.corner T comm,parts,KrausChannel.map_smul]
    rfl
  rw [← P.average_sup,← R.output,M.entropy_split _ _ pos (M.probabilities ρ) _ eq,
    R.outcome_entropy pure,add_sub_cancel_left]

theorem monotone [Nonempty d] (alt : B.IsAlt) {ρ : DensityMatrix d} (pure : IsPure ρ)
    (T : Submodule K V) (comm : ∀ v ∈ T, S ≤ LinearMap.ker (B v))
    (nd : (B.restrict T).Nondegenerate) (disj : Disjoint S T) :
    P.entropy ρ S ≤ P.entropy ρ (S ⊔ T) := by
  obtain ⟨τ,pos,hp,inc⟩ := R.increments pure
  have ker : LinearMap.ker (B.restrict T).flip = ⊥ := by
    refine eq_bot_iff.mpr fun v hv => ?_
    exact nd.2 v fun w => DFunLike.congr_fun (LinearMap.mem_ker.mp hv) w
  have each (i : I) : (finrank K T:ℝ) / 2 * Real.log 2 ≤
      ((P.average T).output (τ i)).vonNeumann := by
    have h := P.lower alt T (τ i) (hp i)
    rw [ker,finrank_bot,Nat.cast_zero,neg_zero,zero_div,Paulis.entropy,sub_nonneg] at h
    exact (le_div_iff₀ Scalar.log_two_pos).mp h
  have h := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (each i) (pos i)
  rw [← sum_mul,M.probabilities,one_mul,← inc T comm,← le_div_iff₀ Scalar.log_two_pos,sub_div] at h
  have dim := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [disj.eq_bot,finrank_bot,add_zero] at dim
  unfold Paulis.entropy
  rw [dim,Nat.cast_add]
  linarith only [h]

end EntanglementCost.Binary.Resolves

end

-- EntanglementCost.Binary.Pullback
/-!
# The algebra of a retained tensor factor

The pullback is injective. Its range has the same dimension as the
Pauli span, so the inclusion built into the channel is an equality.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Submodule LinearMap.BilinForm
open scoped Classical Kronecker Matrix
variable {V d a e : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a] [DecidableEq a]
  [Fintype e] [DecidableEq e] [Nonempty e]
  {B : LinearMap.BilinForm K V} {P : Paulis B d}

def pull (A : Matrix (a × e) d ℂ) : Matrix a a ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun X := Aᴴ * (X ⊗ₖ (1:Matrix e e ℂ)) * A
  map_add' _ _ := by rw [Matrix.add_kronecker,Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by
    simp only [RingHom.id_apply,Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul]

omit [DecidableEq d] [Nonempty d] [Nonempty e] in
theorem pull_inverse (A : Matrix (a × e) d ℂ) (onto : A * Aᴴ = 1) (X : Matrix a a ℂ) :
    A * pull A X * Aᴴ = X ⊗ₖ (1:Matrix e e ℂ) := by
  change A * (Aᴴ * _ * A) * Aᴴ = _
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,onto,Matrix.one_mul,Matrix.mul_assoc,onto,Matrix.mul_one]

omit [Nonempty d] in
theorem pull_range (S : Submodule K V) (A : Matrix (a × e) d ℂ)
    (onto : A * Aᴴ = 1) (size : Fintype.card S = Fintype.card a ^ 2)
    (localObs : ∀ X, pull A X ∈ localSpan P S) :
    LinearMap.range (pull A) = localSpan P S := by
  have inj : Function.Injective (pull A) := by
    intro X Y eq
    have h := pull_inverse A onto X
    rw [eq,pull_inverse A onto] at h
    obtain ⟨i⟩ := ‹Nonempty e›
    ext j k
    simpa using congrArg (fun M : Matrix (a × e) (a × e) ℂ => M (j,i) (k,i)) h.symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro X ⟨Y,rfl⟩
    exact localObs Y
  · have set : P.W '' (S : Set V) = Set.range (fun v : S => P.W v.val) := by
      ext x
      exact ⟨fun ⟨v,hv,h⟩ => ⟨⟨v,hv⟩,h⟩,fun ⟨v,h⟩ => ⟨v,v.property,h⟩⟩
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_matrix,← sq,← size,finrank_self,mul_one,localSpan,set]
    exact finrank_range_le_card (R:=ℂ) (fun v : S => P.W v.val)

theorem erased_mem (alt : B.IsAlt) (nd : B.Nondegenerate) (S : Submodule K V) (X : Matrix d d ℂ) :
    (P.average (B.orthogonal S)).map X ∈ localSpan P S := by
  have mem : X ∈ span ℂ (Set.range P.W) := by rw [P.spans]; exact mem_top
  induction mem using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨v,rfl⟩ := hy
    rw [P.average_basis]
    split
    · rename_i h
      have hv : v ∈ B.orthogonal (B.orthogonal S) :=
        fun y hy => alt.isRefl v y (h hy)
      rw [orthogonal_orthogonal nd alt.isRefl] at hv
      exact Submodule.subset_span ⟨v,hv,rfl⟩
    · exact zero_mem _
  | zero => simp
  | add _ _ _ _ ha hb =>
    rw [Nonadditivity.Channels.KrausChannel.map_add]; exact add_mem ha hb
  | smul _ _ _ ha =>
    rw [Nonadditivity.Channels.KrausChannel.map_smul]; exact Submodule.smul_mem _ _ ha

omit [Nonempty d] in
theorem central {S : Submodule K V} {X : Matrix d d ℂ} (hx : X ∈ localSpan P S)
    (u : B.orthogonal S) : X * P.W u.val = P.W u.val * X := by
  induction hx using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨v,hv,rfl⟩ := hy
    rw [P.comm v,if_pos (show B v u.val = 0 from u.property v hv)]
  | zero => simp
  | add _ _ _ _ ha hb => rw [Matrix.mul_add,Matrix.add_mul,ha,hb]
  | smul _ _ _ ha => rw [Matrix.mul_smul,Matrix.smul_mul,ha]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.FactorEntropy
/-! Averaging the complementary Pauli operators replaces the discarded factor
by the maximally mixed state and preserves the retained marginal. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Nonadditivity Entropy StateEnsembles Channels Finset
open scoped Classical Matrix Kronecker
variable {V d a e : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a] [DecidableEq a]
  [Fintype e] [DecidableEq e] [Nonempty e]
  {B : LinearMap.BilinForm K V} {P : Paulis B d} (A : Matrix (a × e) d ℂ) (h : Aᴴ * A = 1)

omit [Nonempty d] [Nonempty e] in
theorem test_retain (ρ : DensityMatrix d) (X : Matrix a a ℂ) :
    (X * ((retain A h).output ρ).matrix).trace = (pull A X * ρ.matrix).trace := by
  have he : pull A X = observable (sliceK A) X := (slice_observable A X).symm
  rw [he,KrausChannel.output_matrix,KrausChannel.map,observable,Matrix.mul_sum,Matrix.sum_mul,
    Matrix.trace_sum,Matrix.trace_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [retain,Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (sliceK A i)ᴴ]
  simp only [Matrix.mul_assoc]

omit [Nonempty d] [Nonempty e] in
theorem retained_matrix (ρ : DensityMatrix d) (x y : a) :
    ((retain A h).output ρ).matrix x y = ∑ i, (A * ρ.matrix * Aᴴ) (x,i) (y,i) := by
  rw [KrausChannel.output_matrix,KrausChannel.map,Matrix.sum_apply]
  rfl

theorem erased_state (alt : B.IsAlt) (nd : B.Nondegenerate) (S : Submodule K V)
    (onto : A * Aᴴ = 1) (size : Fintype.card S = Fintype.card a ^ 2)
    (localObs : ∀ X, pull A X ∈ localSpan P S) (ρ : DensityMatrix d) :
    (KrausChannel.isometryChannel A h).output ((P.average (B.orthogonal S)).output ρ) =
    ((retain A h).output ρ).tensor (maximallyMixed e) := by
  let σ := (P.average (B.orthogonal S)).output ρ
  have keep : (retain A h).output σ = (retain A h).output ρ := by
    apply DensityMatrix.ext
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro X
    rw [test_retain,test_retain]
    exact P.trace_average _ _ _ (central (localObs X))
  have mem : σ.matrix ∈ LinearMap.range (pull A) := by
    rw [pull_range S A onto size localObs]
    exact erased_mem alt nd S ρ.matrix
  obtain ⟨X,hx⟩ := mem
  have eq : A * σ.matrix * Aᴴ = X ⊗ₖ (1:Matrix e e ℂ) := hx ▸ pull_inverse A onto X
  have part : ((retain A h).output ρ).matrix = (Fintype.card e:ℂ) • X := by
    rw [← keep]
    ext i j
    rw [retained_matrix,eq]
    simp
  apply DensityMatrix.ext
  change ((KrausChannel.isometryChannel A h).output σ).matrix = _
  simp only [KrausChannel.output_matrix,KrausChannel.map,KrausChannel.isometryChannel,
    Fintype.sum_unique,eq,DensityMatrix.tensor_matrix,maximallyMixed] 
  change _ = ((retain A h).output ρ).matrix ⊗ₖ _
  rw [part,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
  simp

theorem factor_entropy (alt : B.IsAlt) (nd : B.Nondegenerate) (S : Submodule K V)
    (onto : A * Aᴴ = 1) (size : Fintype.card S = Fintype.card a ^ 2)
    (localObs : ∀ X, pull A X ∈ localSpan P S) (ρ : DensityMatrix d) :
    P.entropy ρ (B.orthogonal S) = ((retain A h).output ρ).vonNeumann / Real.log 2 := by
  have dim : Fintype.card (B.orthogonal S) = Fintype.card e ^ 2 := by
    have card : Fintype.card d = Fintype.card a * Fintype.card e := by
      have tr := congrArg Matrix.trace h
      rw [Matrix.trace_mul_comm,onto,Matrix.trace_one,Matrix.trace_one,Fintype.card_prod] at tr
      exact_mod_cast tr.symm
    have t := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B:=B) S
    rw [nd.ker_eq_bot,inf_bot_eq,finrank_bot,add_zero] at t
    have c : Fintype.card S * Fintype.card (B.orthogonal S) = Fintype.card V := by
      rw [Module.card_eq_pow_finrank (K:=K) (V:=S),Module.card_eq_pow_finrank (K:=K) (V:=B.orthogonal S),
        Module.card_eq_pow_finrank (K:=K) (V:=V),← pow_add,t]
    rw [size,P.card,card,mul_pow] at c
    exact Nat.eq_of_mul_eq_mul_left (by rw [← size]; positivity) c
  have ll := congrArg (fun n : ℕ => Real.log n) dim
  simp only [Module.card_eq_pow_finrank (K:=K) (V:=B.orthogonal S),K,ZMod.card,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at ll
  rw [Paulis.entropy,← iso_entropy A h,erased_state A h alt nd S onto size localObs,
    DensityMatrix.tensor_entropy,maximallyMixed_entropy,add_div]
  have e : Real.log (Fintype.card e) / Real.log 2 = finrank K (B.orthogonal S) / (2:ℝ) := by
    rw [div_eq_iff Scalar.log_two_pos.ne']
    linarith only [ll]
  rw [e,add_sub_cancel_right]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Swap
/-! The two marginal channels of a factorization have the same entropy
on pure inputs. Their pulled-back observables commute. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels Finset
open scoped Classical Matrix Kronecker
variable {d a e : Type} [Fintype d] [DecidableEq d] [Fintype a] [DecidableEq a]
    [Fintype e] [DecidableEq e] (A : Matrix (a × e) d ℂ)

def swap := A.submatrix (Equiv.prodComm e a) (Equiv.refl d)

omit [Fintype d] [DecidableEq a] [DecidableEq e] in
theorem swap_iso (h : Aᴴ * A = 1) : (swap A)ᴴ * swap A = 1 := by
  rw [swap,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,h,Matrix.submatrix_one_equiv]

omit [DecidableEq d] [Fintype a] [Fintype e] in
theorem swap_onto (h : A * Aᴴ = 1) : swap A * (swap A)ᴴ = 1 := by
  rw [swap,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,h,Matrix.submatrix_one_equiv]

omit [Fintype d] [DecidableEq d] [DecidableEq e] in
theorem swap_pull (Y : Matrix e e ℂ) :
    pull (swap A) Y = Aᴴ * ((1:Matrix a a ℂ) ⊗ₖ Y) * A := by
  let f := Equiv.prodComm e a
  have h : Y ⊗ₖ (1:Matrix a a ℂ) = ((1:Matrix a a ℂ) ⊗ₖ Y).submatrix f f := by
    ext x y
    simp only [f,Matrix.submatrix_apply,Equiv.prodComm_apply]
    exact mul_comm _ _
  change (swap A)ᴴ * (Y ⊗ₖ (1:Matrix a a ℂ)) * swap A = _
  rw [h,swap,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  rfl

omit [DecidableEq d] in
theorem cross_comm (onto : A * Aᴴ = 1) (X : Matrix a a ℂ) (Y : Matrix e e ℂ) :
    pull A X * pull (swap A) Y = pull (swap A) Y * pull A X := by
  rw [swap_pull]
  change Aᴴ * (X ⊗ₖ (1:Matrix e e ℂ)) * A * _ = _ * (Aᴴ * (X ⊗ₖ (1:Matrix e e ℂ)) * A)
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc A Aᴴ,onto,Matrix.one_mul]
  rw [← Matrix.mul_assoc (X ⊗ₖ _),← Matrix.mul_assoc ((1:Matrix a a ℂ) ⊗ₖ _),
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

theorem swap_entropy (h : Aᴴ * A = 1) {ρ : DensityMatrix d} (pure : IsPure ρ) :
    ((retain A h).output ρ).vonNeumann = ((retain (swap A) (swap_iso A h)).output ρ).vonNeumann := by
  let σ := (KrausChannel.isometryChannel A h).output ρ
  have eq : σ.matrix = A * ρ.matrix * Aᴴ := by
    simp only [σ,KrausChannel.output_matrix,KrausChannel.map,KrausChannel.isometryChannel,
      Fintype.sum_unique]
  have ps : IsPure σ := by
    obtain ⟨v,hv⟩ := pure
    refine ⟨A *ᵥ v,?_⟩
    rw [eq,hv,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]
  have l : (retain A h).output ρ = alice σ := by
    apply DensityMatrix.ext
    ext x y
    simp only [retained_matrix,alice,Matrix.sum_apply,Matrix.submatrix_apply,eq]
  have r : (retain (swap A) (swap_iso A h)).output ρ = alice (flipState σ) := by
    apply DensityMatrix.ext
    ext x y
    simp only [retained_matrix,alice,Matrix.sum_apply,Matrix.submatrix_apply,flipState,
      DensityMatrix.reindex,Matrix.reindex_apply,eq]
    rfl
  rw [l,r]
  exact (pure_flip ps).2

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Duality
/-! Complementarity for the entropy on nondegenerate Pauli subspaces. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Nonadditivity Entropy Channels Finset LinearMap.BilinForm
open scoped Classical Matrix Kronecker
variable {V d a e : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a] [DecidableEq a] [Nonempty a]
  [Fintype e] [DecidableEq e] [Nonempty e]
  {B : LinearMap.BilinForm K V} {P : Paulis B d} (A : Matrix (a × e) d ℂ)

omit [Nonempty a] in
theorem swap_local (alt : B.IsAlt) (nd : B.Nondegenerate) (S : Submodule K V)
    (onto : A * Aᴴ = 1) (size : Fintype.card S = Fintype.card a ^ 2)
    (localObs : ∀ X, pull A X ∈ localSpan P S) (Y : Matrix e e ℂ) :
    pull (swap A) Y ∈ localSpan P (B.orthogonal S) := by
  let Z := pull (swap A) Y
  have comm (v : S) : P.W v.val * Z * (P.W v.val)ᴴ = Z := by
    have mem : P.W v.val ∈ LinearMap.range (pull A) := by
      rw [pull_range S A onto size localObs]
      exact Submodule.subset_span ⟨_,v.property,rfl⟩
    obtain ⟨X,hx⟩ := mem
    have h : P.W v.val * Z = Z * P.W v.val := hx ▸ cross_comm A onto X Y
    rw [h,Matrix.mul_assoc,← Matrix.star_eq_conjTranspose,(P.unit _).2,Matrix.mul_one]
  have ee : (P.average S).map Z = Z := by
    simp only [Paulis.average,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,
      Paulis.operators,comm,← sum_smul]
    simp
  have he := erased_mem (P:=P) alt nd (B.orthogonal S) Z
  rw [orthogonal_orthogonal nd alt.isRefl,ee] at he
  exact he

theorem Paulis.duality (P : Paulis B d) (alt : B.IsAlt) (nd : B.Nondegenerate)
    (S : Submodule K V) (ns : (B.restrict S).Nondegenerate)
    {ρ : DensityMatrix d} (pure : IsPure ρ) :
    P.entropy ρ S = P.entropy ρ (B.orthogonal S) := by
  obtain ⟨hc,nt⟩ := complement alt nd S ns
  obtain ⟨a,⟨L⟩⟩ := exists_paulis (B.restrict S) (fun x => alt x.val) ns
  obtain ⟨e,⟨R⟩⟩ := exists_paulis (B.restrict (B.orthogonal S)) (fun x => alt x.val) nt
  have dim : Fintype.card d = Fintype.card a * Fintype.card e := by
    have eq := Fintype.card_congr (S.prodEquivOfIsCompl (B.orthogonal S) hc).toEquiv
    rw [Fintype.card_prod,L.card,R.card,P.card,← mul_pow] at eq
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) eq.symm
  obtain ⟨A,h,onto,loc⟩ := factor alt nd P S ns L.card dim
  have l := factor_entropy A h alt nd S onto L.card (P:=P) loc ρ
  have r := factor_entropy (swap A) (swap_iso A h) alt nd (B.orthogonal S)
    (swap_onto A onto) R.card (swap_local A alt nd S onto L.card (P:=P) loc) ρ
  rw [orthogonal_orthogonal nd alt.isRefl] at r
  rw [r,l,swap_entropy A h pure]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Weak
/-! Weak monotonicity for three disjoint tensor factors. -/
noncomputable section
namespace EntanglementCost.Binary
open Module Nonadditivity Entropy Submodule
open scoped Classical
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] [Nonempty d] {B : LinearMap.BilinForm K V}

omit [Fintype V] [DecidableEq V] in
theorem perp_sum (B : LinearMap.BilinForm K V) (G R : Submodule K V) :
    B.orthogonal (G ⊔ R) = B.orthogonal G ⊓ B.orthogonal R := by
  apply le_antisymm
  · exact le_inf (LinearMap.BilinForm.orthogonal_le le_sup_left)
      (LinearMap.BilinForm.orthogonal_le le_sup_right)
  · intro v hv z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    change B (x+y) v = 0
    exact (congrArg (fun f : V →ₗ[K] K => f v) (map_add B x y)).trans
      ((congrArg₂ (· + ·) (show B x v = 0 from hv.1 _ hx)
        (show B y v = 0 from hv.2 _ hy)).trans (zero_add _))

omit [Fintype V] [DecidableEq V] in
theorem sum_nd (alt : B.IsAlt) {G R : Submodule K V}
    (g : (B.restrict G).Nondegenerate) (r : (B.restrict R).Nondegenerate)
    (gr : G ≤ B.orthogonal R) : (B.restrict (G ⊔ R)).Nondegenerate := by
  apply (show (B.restrict (G ⊔ R)).IsAlt from fun x => alt x.val).isRefl.nondegenerate_iff_separatingLeft.mpr
  intro v hv
  have h (x) (hx : x ∈ G ⊔ R) : B v.val x = 0 := hv ⟨x,hx⟩
  obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp v.property
  have ex : x = 0 := by
    have z : (⟨x,hx⟩ : G) = 0 := by
      apply g.1
      intro t
      have k := h t.val ((show G ≤ G ⊔ R from le_sup_left) t.property)
      have o : B y t.val = 0 := gr t.property _ hy
      rw [← e,map_add,LinearMap.add_apply,o,add_zero] at k
      exact k
    exact congrArg Subtype.val z
  have ey : y = 0 := by
    have z : (⟨y,hy⟩ : R) = 0 := by
      apply r.1
      intro t
      have k := h t.val ((show R ≤ G ⊔ R from le_sup_right) t.property)
      rw [← e,ex,zero_add] at k
      exact k
    exact congrArg Subtype.val z
  exact Subtype.ext (e.symm.trans (by simp [ex,ey]))

theorem Paulis.weak (P : Paulis B d) (alt : B.IsAlt) (nd : B.Nondegenerate)
    (G R T : Submodule K V) (g : (B.restrict G).Nondegenerate) (r : (B.restrict R).Nondegenerate)
    (gr : G ≤ B.orthogonal R) (tg : T ≤ B.orthogonal G) (tr : T ≤ B.orthogonal R)
    {ρ : DensityMatrix d} (pure : IsPure ρ) :
    P.entropy ρ R + P.entropy ρ T ≤ P.entropy ρ (G ⊔ R) + P.entropy ρ (G ⊔ T) := by
  let L := B.orthogonal (G ⊔ R)
  have h := (complement alt nd G g).1
  have eq : L = B.orthogonal G ⊓ B.orthogonal R := perp_sum B G R
  have sub : T ≤ L := eq.symm ▸ le_inf tg tr
  have e : L ⊔ G = B.orthogonal R := by
    rw [sup_comm,eq,← sup_inf_assoc_of_le _ gr,h.sup_eq_top,top_inf_eq]
  have a : L ⊔ (G ⊔ T) = B.orthogonal R := by
    rw [← sup_assoc,e,sup_eq_left.mpr tr]
  have b : L ⊓ (G ⊔ T) = T := by
    have disj : Disjoint G L := h.disjoint.mono_right (eq.le.trans inf_le_left)
    rw [inf_comm,sup_comm G,sup_inf_assoc_of_le _ sub,disj.eq_bot,sup_bot_eq]
  have k := P.submodular ρ L (G ⊔ T)
  rw [a,b] at k
  rw [P.duality alt nd R r pure,P.duality alt nd (G ⊔ R) (sum_nd alt g r gr) pure]
  exact k

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.SiteDef
/-! The measured subspaces at one site. The two control systems may sit
inside a larger system containing all other uses of the channel. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy
open scoped Classical
variable {V d : Type} [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  [Fintype d] [DecidableEq d] {b : ℕ} {B : LinearMap.BilinForm K V}

structure Axes (B : LinearMap.BilinForm K V) (b : ℕ) where
  Y : Fin 3 → Space b →ₗ[K] V
  iso : ∀ i x y, B (Y i x) (Y i y) = 0
  cross : ∀ i j, i ≠ j → ∀ x y, B (Y i x) (Y j y) = dot b x y

namespace Axes
variable (F : Axes B b) (A C : Auto (Space b))

def label (l : Fin 3) := (F.Y l).comp (coefficients A C l).toLinearMap

def rotate (i : Fin 3) : Axes B b where
  Y l := F.Y (l+i)
  iso l := F.iso (l+i)
  cross l r h := F.cross (l+i) (r+i) (fun he => h (add_right_cancel he))

end Axes

structure Site (B : LinearMap.BilinForm K V) (b : ℕ) where
  left : Axes B b
  right : Axes B b
  cross : ∀ i j x y, B (left.Y i x) (right.Y j y) = 0

def reading (P : Paulis B d) (ρ : DensityMatrix d) (S : Submodule K V) : ℝ :=
  ((P.average S).output ρ).vonNeumann

namespace Site
variable (F : Site B b) (A C : Auto (Space b))

def X (i : Fin 6) := F.left.Y (firstAxis i)
def T (i : Fin 6) := ((F.right.rotate (firstAxis i)).label A C (setting i).2)

def first (i : Fin 6) := LinearMap.range (F.X i)
def second (i : Fin 6) := LinearMap.range (F.right.Y (secondAxis i))
def sum (i : Fin 6) := LinearMap.range (F.X i + F.T A C i)
def both (i : Fin 6) := F.first i ⊔ F.second i

def value (P : Paulis B d) (ρ : DensityMatrix d) (i : Fin 6) :=
  reading P ρ (F.sum A C i) + (reading P ρ (F.first i) +
    reading P ρ (F.second i) - reading P ρ (F.both i))

end Site
end EntanglementCost.Binary

end


