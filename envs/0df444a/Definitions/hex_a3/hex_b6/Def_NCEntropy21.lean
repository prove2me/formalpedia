-- Prove2me | Definitions.hex_a3.hex_b6.Def_NCEntropy21
-- name    : NCEntropy21
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:51:57.09862+00:00
-- url     : https://prove2.me/theorems/a3b6fa9b-fee9-5057-8801-9c188df46ea0
-- title:
--   Information in the exposed second array
-- statement:
--   Let $M$ denote the first reports, $S$ the switched ports and $Y_S$ their exposed symbols of $b$ bits each. The quantity $b|S|-H(Y_S\mid M)$ measures how far these symbols are from uniform given the reports. Bounding the cost of the ordinary masks outside $S$ transfers the quantum information estimate to a lower bound on the mean of this classical deficit. The calculation includes both full words and hashes.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.EffectiveReadout, Noncomputability.StateSectors, Noncomputability.JointBasis, Noncomputability.SectorReduction.

import Definitions.hex_81.hex_81.Def_NCEntropy20
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Spectrum

/- Noncomputability.EffectiveReadout -/
section
/-! # Activation for the computed channels under the four readout inequalities -/
namespace Noncomputability.Layout
open Nonadditivity Channels Graph FlagEntropy Switching RealPauli Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000

/-- All comparisons between first and second observations enter through
the marginal and extra information inequalities of the readout. -/
theorem Ports.readout {b : ℕ} (C : Ports b) (p : ℝ) (hp : 0 ≤ p)
    (small : p ≤ 1/(20*(1+17090328))) (bounds : C.Bounds p) (info : C.Information p) :
    C.ReadoutEstimate p := by
  intro n d e
  obtain ⟨A,hA,_,_,blocks,_,pairs⟩ := bounds n
  obtain ⟨J,hJ,tensor,_,_,estimate⟩ := info n
  refine ⟨A,J,hA,hJ,blocks,tensor,?_⟩
  intro v hv up w T D B ι _ _ _ _ _ _ _ r ρ Δ H K f V M g Ξ checks
  obtain ⟨floor,_,_,stable,high,_,_,_,upgrade⟩ := pairs v hv
  have hd : 0 ≤ Δ := by
    apply sub_nonneg.mpr
    refine ρ.marginalA.vonNeumann_le_log_card.trans_eq ?_
    have dim : (Fintype.card (Survival.Rows (total b*n) 1) : ℝ) = (2:ℝ)^(total b*n) := by
      simp [Survival.Rows, Sharing.Word, ZMod.card, pow_mul]
    rw [QIT.log2, dim, Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne']
  have low : 40*(n : ℝ) ≤ H + 345*n := by
    have h : 0 ≤ 630*p*n := by positivity
    dsimp only [H,ρ]
    linarith only [floor,stable,h,Nat.cast_nonneg (α := ℝ) n]
  have full (t) : r.info C t univ ≤ p * (∑ i, r.width t i) + K := by
    refine le_trans (estimate ι (r.input t univ)).1 ?_
    have bound := mul_le_mul_of_nonneg_left
      (add_le_add (checks.marginal t univ) (checks.size t univ)) hp
    unfold K
    unfold Readouts.bits Readouts.labelEntropy at bound
    linarith only [bound]
  have split (t S) : r.loss t S ≤ Δ + r.info C t S + 4*(H + K) := by
    linarith only [checks.extra t S, checks.uniform t S]
  obtain ⟨many,switched,deficit,read⟩ :=
    activated_scale w hp r.q r.nonneg r.one r.loss
      (fun t => readout_zero (r.width t) (r.state t))
      (fun t => readout_super (r.width t) (r.state t))
      (fun t => ∑ i, r.width t i) (r.info C) 17090328 Δ H M V
      (by norm_num) small hd low high (upgrade up) rfl full split
  refine ⟨many,switched,deficit,read,?_⟩
  refine joined_scale w hp r.q r.nonneg r.one (r.info C) (r.joined C p J) r.width
    17090328 Δ M Ξ (by norm_num) small many deficit read rfl ?_
  intro t S
  refine le_trans ?_ (estimate ι (r.input t S)).2
  exact sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (checks.marginal t S) (checks.size t S)) (by positivity))) le_rfl

theorem effective_readout {α : Type} [Primcodable α] {b : α → ℕ} (hb : Primrec b)
    (p : α → Fraction) (hp : Primrec p)
    (range : ∀ t, (p t).val ∈ Set.Icc (0 : ℝ) (1/(20*(1+17090328)))) :
    ∃ (k : α → ℕ) (s₁ s₂ s₃ : α → MatrixCode),
      Primrec k ∧ Primrec s₁ ∧ Primrec s₂ ∧ Primrec s₃ ∧
      ∀ t, 8 ≤ b t → ∃ C : Ports (b t), C.Valid (p t).val ∧
        C.DescribedBy (k t) (s₁ t) (s₂ t) (s₃ t) ∧ C.Information (p t).val ∧
        C.Bounds (p t).val ∧ C.ReadoutEstimate (p t).val := by
  obtain ⟨k,s₁,s₂,s₃,hk,h₁,h₂,h₃,h⟩ :=
    effective_cycle hb p hp (fun t => ⟨(range t).1,(range t).2.trans (by norm_num)⟩)
  refine ⟨k,s₁,s₂,s₃,hk,h₁,h₂,h₃,fun t ht => ?_⟩
  obtain ⟨C,v,desc,info,hbnd⟩ := h t ht
  have bounds := hbnd (range t).2
  exact ⟨C,v,desc,info,bounds,C.readout _ (range t).1 (range t).2 bounds info⟩

end Noncomputability.Layout
end

/- Noncomputability.StateSectors -/
section
/-! # Choosing a sector basis after a permutation of the input coordinates -/

namespace Noncomputability.ReferencePurity
open scoped Matrix Kronecker ComplexOrder

/-- Split the input into two registers and rotate the first. The resulting
state has the original entropy and the indicated blocks on the second register. -/
theorem state_sectors {A I B : Type} [Fintype A] [DecidableEq A] [Fintype I]
    [DecidableEq I] [Fintype B] [DecidableEq B] (P : A ≃ I × B)
    (L : unitary (Matrix I I ℂ)) (ρ : QIT.State (Unit × A)) :
    ∃ σ : QIT.State (I × B), σ.vonNeumann = ρ.vonNeumann ∧
      ∀ i j, block σ.matrix i j = block ((L.val ⊗ₖ (1 : Matrix B B ℂ)) *
        (block ρ.matrix () ()).submatrix P.symm P.symm * (L.val ⊗ₖ (1 : Matrix B B ℂ))ᴴ) i j := by
  let f := (Equiv.uniqueProd A Unit).trans P
  let τ := ρ.reindex f
  let M := L.val ⊗ₖ (1 : Matrix B B ℂ)
  have hM : Mᴴ * M = 1 := by
    have hL : L.valᴴ * L.val = 1 := L.property.1
    unfold M
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      hL, Matrix.one_mul, Matrix.one_kronecker_one]
  let σ : QIT.State (I × B) :=
    ⟨M * τ.matrix * Mᴴ, τ.pos.mul_mul_conjTranspose_same M, by
      rw [Matrix.trace_mul_cycle, hM, Matrix.one_mul, τ.trace_eq_one]⟩
  exact ⟨σ, (Sharing.entropy_conjugation τ σ M hM rfl).trans
    (QIT.State.vonNeumann_reindex ρ f), fun _ _ => rfl⟩

end Noncomputability.ReferencePurity
end

/- Noncomputability.JointBasis -/
section
/-! # One orthonormal basis for a commuting family of matrices -/
namespace Noncomputability.ReferencePurity
open Module.End
open scoped Classical Matrix

variable {I B : Type} [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
/-- Take an orthonormal basis in each joint eigenspace. The disjoint
union of their index sets is finite even if the family is infinite. -/
private theorem joint_vectors (T : I → Module.End ℂ (EuclideanSpace ℂ B))
    (symm : ∀ i, (T i).IsSymmetric) (comm : ∀ i j, Commute (T i) (T j)) :
    ∃ v : OrthonormalBasis B ℂ (EuclideanSpace ℂ B), ∀ i y, ∃ c : ℂ, T i (v y) = c • v y := by
  let S (f : I → ℂ) := ⨅ i, eigenspace (T i) (f i)
  have decomp : DirectSum.IsInternal S :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute symm (fun i j _ => comm i j)
  have orth := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces symm
  let w (f : I → ℂ) := (stdOrthonormalBasis ℂ (S f)).toBasis
  let v := decomp.collectedBasis w
  have hv : Orthonormal ℂ v := by
    apply DirectSum.IsInternal.collectedBasis_orthonormal orth
    intro f
    simpa only [w, OrthonormalBasis.coe_toBasis] using (stdOrthonormalBasis ℂ (S f)).orthonormal
  let J := Σ f : I → ℂ, Fin (Module.finrank ℂ (S f))
  haveI : Finite J := v.linearIndependent.finite
  letI : Fintype J := Fintype.ofFinite J
  let e : J ≃ B := Fintype.equivOfCardEq
    ((Module.finrank_eq_card_basis v).symm.trans finrank_euclideanSpace)
  refine ⟨(v.toOrthonormalBasis hv).reindex e, fun i y => ⟨(e.symm y).1 i, ?_⟩⟩
  rw [OrthonormalBasis.reindex_apply, Module.Basis.coe_toOrthonormalBasis]
  have mem : v (e.symm y) ∈ S (e.symm y).1 := decomp.collectedBasis_mem w (e.symm y)
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp mem i)

theorem joint_basis_hermitian (X : I → Matrix B B ℂ) (herm : ∀ i, (X i)ᴴ = X i)
    (comm : ∀ i j, X i * X j = X j * X i) :
    ∃ L : unitary (Matrix B B ℂ), ∀ i x y, x ≠ y → (L.val * X i * L.valᴴ) x y = 0 := by
  let T (i : I) := (X i).toEuclideanLin
  have symm (i) : (T i).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr (herm i)
  have commute (i j) : Commute (T i) (T j) := by
    change Matrix.toLpLin 2 2 (X i) ∘ₗ Matrix.toLpLin 2 2 (X j) =
      Matrix.toLpLin 2 2 (X j) ∘ₗ Matrix.toLpLin 2 2 (X i)
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, comm]
  obtain ⟨v,hv⟩ := joint_vectors T symm commute
  let V : unitary (Matrix B B ℂ) :=
    ⟨(EuclideanSpace.basisFun B ℂ).toBasis.toMatrix v.toBasis,
      (EuclideanSpace.basisFun B ℂ).toMatrix_orthonormalBasis_mem_unitary v⟩
  refine ⟨star V, fun i x y hxy => ?_⟩
  obtain ⟨c,hc⟩ := hv i y
  have col : (X i * V.val).col y = c • V.val.col y := by
    exact congrArg WithLp.ofLp hc
  change (V.valᴴ * X i * (V.valᴴ)ᴴ) x y = 0
  rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  change (V.valᴴ *ᵥ ((X i * V.val).col y)) x = 0
  rw [col, Matrix.mulVec_smul]
  change c * (V.valᴴ * V.val) x y = 0
  rw [show V.valᴴ * V.val = 1 from V.property.1, Matrix.one_apply_ne hxy, mul_zero]

/-- Commuting unitaries have commuting Hermitian real and imaginary parts. -/
theorem joint_basis (X : I → Matrix B B ℂ)
    (unit : ∀ i, X i ∈ unitary (Matrix B B ℂ)) (comm : ∀ i j, X i * X j = X j * X i) :
    ∃ L : unitary (Matrix B B ℂ), ∀ i x y, x ≠ y → (L.val * X i * L.valᴴ) x y = 0 := by
  have cross (i j) : Commute (X i) (X j)ᴴ := by
    have eq := congrArg (fun M => (X j)ᴴ * M * (X j)ᴴ) (comm j i)
    simp only [← Matrix.mul_assoc, show (X j)ᴴ * X j = 1 from (unit j).1,
      Matrix.one_mul, Matrix.mul_assoc _ (X j) (X j)ᴴ, show X j * (X j)ᴴ = 1 from (unit j).2,
      Matrix.mul_one] at eq
    exact eq
  let Y : I × Bool → Matrix B B ℂ := fun (i,s) =>
    if s then X i + (X i)ᴴ else Complex.I • (X i - (X i)ᴴ)
  have symm : ∀ a, (Y a)ᴴ = Y a := by
    rintro ⟨i,_|_⟩
    · change (Complex.I • (X i - (X i)ᴴ))ᴴ = Complex.I • (X i - (X i)ᴴ)
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]
    · change (X i + (X i)ᴴ)ᴴ = X i + (X i)ᴴ
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  have pair (a b) : Y a * Y b = Y b * Y a := by
    obtain ⟨i,s⟩ := a
    obtain ⟨j,t⟩ := b
    have h : Commute (X i) (X j) := comm i j
    have h' : Commute (X i)ᴴ (X j)ᴴ := h.star_star
    have hi : Commute (Y (i,s)) (X j) := by
      cases s
      · exact (h.sub_left (cross j i).symm).smul_left Complex.I
      · exact h.add_left (cross j i).symm
    have hj : Commute (Y (i,s)) (X j)ᴴ := by
      cases s
      · exact ((cross i j).sub_left h').smul_left Complex.I
      · exact (cross i j).add_left h'
    cases t
    · exact (hi.sub_right hj).smul_right Complex.I
    · exact hi.add_right hj
  obtain ⟨L,hL⟩ := joint_basis_hermitian Y symm pair
  refine ⟨L, fun i x y hn => ?_⟩
  have a := hL (i,true) x y hn
  have b := hL (i,false) x y hn
  simp only [Y, if_true, Bool.false_eq_true, if_false, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] at a b
  have diff := (mul_eq_zero.mp b).resolve_left Complex.I_ne_zero
  rw [sub_eq_zero.mp diff] at a ⊢
  exact (mul_eq_zero.mp ((two_mul _).trans a)).resolve_left two_ne_zero

end Noncomputability.ReferencePurity
end

/- Noncomputability.SectorReduction -/
section
/-! # A single classical register for all outside flags

Twirl the selected ports first, leaving the other ports untouched. In a
joint eigenbasis of the surviving observables the result is block diagonal.
The same blocks work for every subsequent choice of outside noise.
-/
namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b : ℕ} (e : Label d ≃+ Survival.Label b 1)
    {n k m : ℕ} (s : (Fin k ⊕ Fin m) ≃ Fin n) (K : Fin k → AddSubgroup (Dual d))
    (A : Dual (portWidths d n) → unitary (Register (b*n) 1))
    (act : ActsBySigns (portWidths d n) (flatEquiv d e n) A)
    (U : Dual (portWidths d m) → unitary (Register (b*m) 1))
    (actU : ActsBySigns (portWidths d m) (flatEquiv d e m) U)

include act actU

private theorem projected_blocks
    (P : Survival.Rows (b*n) 1 ≃ Survival.Rows (b*k) 1 × Survival.Rows (b*m) 1)
    (hP : ∀ x : Label (portWidths d n), (W (flatEquiv d e n x)).submatrix P.symm P.symm =
        W (flatEquiv d e k (fun i => x (s (.inl i.1),i.2))) ⊗ₖ
        W (flatEquiv d e m (fun i => x (s (.inr i.1),i.2))))
    (L : unitary (Register (b*k) 1))
    (hL : ∀ x : Label (portWidths d k), (∀ φ ∈ bundle d K, φ x = 0) →
      ∀ i j, i ≠ j → (L.val * W (flatEquiv d e k x) * L.valᴴ) i j = 0)
    (G₀ G : Fin n → AddSubgroup (Dual d))
    (h₀ : ∀ i, G₀ (s (.inl i)) = K i) (z₀ : ∀ i, G₀ (s (.inr i)) = ⊥)
    (hG : ∀ i, G (s (.inl i)) = K i) (X : Register (b*n) 1)
    (i j : Survival.Rows (b*k) 1) :
    (i ≠ j → sectorBlock P L i j (noiseMap A (bundle d G₀) X) = 0) ∧
    sectorBlock P L i j (noiseMap A (bundle d G) X) =
      noiseMap U (bundle d (fun t => G (s (.inr t))))
        (sectorBlock P L i j (noiseMap A (bundle d G₀) X)) := by
  have span : X ∈ Submodule.span ℂ (Set.range (fun x => W (flatEquiv d e n x))) := by
    rw [(pauli_basis (portWidths d n) (flatEquiv d e n)).span]
    exact Submodule.mem_top
  induction span using Submodule.span_induction with
  | zero => simp
  | add X Y _ _ hX hY =>
    simp only [map_add, hX.2, hY.2]
    exact ⟨fun hij => by rw [hX.1 hij,hY.1 hij,add_zero], trivial⟩
  | smul c X _ hX =>
    simp only [map_smul, hX.2]
    exact ⟨fun hij => by rw [hX.1 hij, smul_zero], trivial⟩
  | mem X h =>
    obtain ⟨x,rfl⟩ := h
    let l : Label (portWidths d k) := fun a => x (s (.inl a.1),a.2)
    let r : Label (portWidths d m) := fun a => x (s (.inr a.1),a.2)
    have test₀ : (∀ φ ∈ bundle d G₀, φ x = 0) ↔ ∀ φ ∈ bundle d K, φ l = 0 := by
      rw [partition_survives d s, show (fun t => G₀ (s (.inl t))) = K from funext h₀,
        show (fun t => G₀ (s (.inr t))) = ⊥ from funext z₀, bundle_bot]
      simp [l]
      exact fun _ => rfl
    have test : (∀ φ ∈ bundle d G, φ x = 0) ↔ (∀ φ ∈ bundle d K, φ l = 0) ∧
        (∀ φ ∈ bundle d (fun t => G (s (.inr t))), φ r = 0) := by
      rw [partition_survives d s, show (fun t => G (s (.inl t))) = K from funext hG]
    dsimp only
    rw [noise_character _ _ A act (bundle d G₀) x, noise_character _ _ A act (bundle d G) x]
    by_cases hl : ∀ φ ∈ bundle d K, φ l = 0
    · rw [if_pos (test₀.mpr hl), sector_product P L i j _ _ _ (hP x)]
      refine ⟨fun hij => by rw [hL l hl i j hij, zero_smul], ?_⟩
      rw [map_smul, noise_character _ _ U actU _ r]
      by_cases hr : ∀ φ ∈ bundle d (fun t => G (s (.inr t))), φ r = 0
      · rw [if_pos (test.mpr ⟨hl,hr⟩), if_pos hr, sector_product P L i j _ _ _ (hP x)]
      · rw [if_neg fun h => hr (test.mp h).2, if_neg hr, map_zero, smul_zero]
    · rw [if_neg (mt test₀.mp hl), if_neg fun h => hl (test.mp h).1]
      simp

/-- No product assumption on the input. The state σ is chosen before G. -/
theorem sector_reduction
    (comm : ∀ x y : Label (portWidths d k),
      (∀ φ ∈ bundle d K, φ x = 0) → (∀ φ ∈ bundle d K, φ y = 0) →
      W (flatEquiv d e k x) * W (flatEquiv d e k y) =
        W (flatEquiv d e k y) * W (flatEquiv d e k x))
    (ρ : QIT.State (Unit × Survival.Rows (b*n) 1)) :
    ∃ σ : QIT.State (Survival.Rows (b*k) 1 × Survival.Rows (b*m) 1),
      (∀ i j, i ≠ j → block σ.matrix i j = 0) ∧
      ∀ (G : Fin n → AddSubgroup (Dual d)), (∀ i, G (s (.inl i)) = K i) →
        (twirlState A (bundle d G) ρ).vonNeumann =
          (twirlState U (bundle d (fun t => G (s (.inr t)))) σ).vonNeumann := by
  obtain ⟨P,hP⟩ := split_pauli d e s
  let T := {x : Label (portWidths d k) // ∀ φ ∈ bundle d K, φ x = 0}
  obtain ⟨L,hL⟩ := joint_basis (fun x : T => W (flatEquiv d e k x.val))
    (fun _ => W_unitary _) (fun x y => comm _ _ x.property y.property)
  let G₀ (j : Fin n) := Sum.elim K (fun _ => (⊥ : AddSubgroup (Dual d))) (s.symm j)
  have h₀ (i) : G₀ (s (.inl i)) = K i := by simp [G₀]
  have z₀ (i) : G₀ (s (.inr i)) = ⊥ := by simp [G₀]
  obtain ⟨σ,_,blocks⟩ := state_sectors P L (twirlState A (bundle d G₀) ρ)
  have eqσ (i j) : block σ.matrix i j =
      sectorBlock P L i j (noiseMap A (bundle d G₀) (block ρ.matrix () ())) := by
    rw [blocks, noise_block]
    rfl
  have fact := fun G hG => projected_blocks d e s K A act U actU P hP L
    (fun x hx => hL ⟨x,hx⟩) G₀ G h₀ z₀ hG (block ρ.matrix () ())
  refine ⟨σ, fun i j hij => (eqσ i j).trans ((fact G₀ h₀ i j).1 hij), ?_⟩
  intro G hG
  obtain ⟨τ,ent,entries⟩ := state_sectors P L (twirlState A (bundle d G) ρ)
  have eq : τ = twirlState U (bundle d (fun t => G (s (.inr t)))) σ := by
    apply QIT.State.ext
    ext ⟨i,x⟩ ⟨j,y⟩ : 1
    have entry : block τ.matrix i j =
        block (twirlState U (bundle d (fun t => G (s (.inr t)))) σ).matrix i j := by
      rw [entries, noise_block, noise_block, eqσ]
      exact (fact G hG i j).2
    exact congrArg (fun Z => Z x y) entry
  rw [← ent, eq]

end Noncomputability.Mask
end

/- Noncomputability.ClassicalTwirl -/
section
/-! # Entropy of a local twirl with a classical reference -/
namespace Noncomputability.ReferencePurity
open scoped Matrix Classical

/-- A local twirl leaves the classical probabilities unchanged and acts
separately on each conditional state, including labels of weight zero. -/
theorem cq_twirl_entropy {ι B G : Type} [Fintype ι] [DecidableEq ι] [Fintype B]
    [DecidableEq B] [AddGroup G] [Fintype G]
    (U : G → unitary (Matrix B B ℂ)) (H : AddSubgroup G) (E : QIT.Ensemble ι B) :
    (twirlState U H E.cqState).vonNeumann = E.cqState.marginalA.vonNeumann +
      ∑ x, (E.probs x : ℝ) *
        (twirlState U H ((E.states x).reindex (Equiv.uniqueProd B Unit).symm)).vonNeumann := by
  let e := Equiv.uniqueProd B Unit
  let F : QIT.Ensemble ι B := {
    probs := E.probs
    weights_sum := E.weights_sum
    states := fun x => (twirlState U H ((E.states x).reindex e.symm)).reindex e }
  have diag (D : QIT.Ensemble ι B) (x : ι) :
      block D.cqState.matrix x x = (D.probs x : ℂ) • (D.states x).matrix :=
    QIT.Classical.cqState_block_self D x
  have off (D : QIT.Ensemble ι B) {x y : ι} (h : x ≠ y) :
      block D.cqState.matrix x y = 0 :=
    QIT.Classical.cqState_block_ne D h
  have output (x : ι) : (F.states x).matrix =
      (Fintype.card H : ℂ)⁻¹ •
        ∑ g : H, (U g.val).val * (E.states x).matrix * (U g.val).valᴴ :=
    twirl_block U H ((E.states x).reindex e.symm) () ()
  have eq : twirlState U H E.cqState = F.cqState := by
    apply QIT.State.ext
    ext ⟨x,i⟩ ⟨y,j⟩ : 1
    change block (twirlState U H E.cqState).matrix x y i j = block F.cqState.matrix x y i j
    rw [twirl_block]
    by_cases h : x = y
    · subst y
      rw [diag, diag, output]
      simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
      rw [smul_comm]
    · rw [off E h, off F h]
      simp
  rw [eq, QIT.cqState_vonNeumann, QIT.cqState_marginalA_vonNeumann]
  simp only [F, QIT.State.vonNeumann_reindex]
  rfl

end Noncomputability.ReferencePurity
end

/- Noncomputability.ClassicalCost -/
section
/-! # Ordinary masking with a classical register kept in the output -/
namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1400000

/-- Condition on the classical index first. Its entropy occurs in both
outputs and cancels. The conditional inputs may be mixed or entangled. -/
theorem classical_cost {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b k : ℕ} (e : Label d ≃+ Survival.Label b k)
    (U : Dual d → unitary (Register b k)) (act : ActsBySigns d e U)
    (m : ℕ) (count : Fintype.card Ω = 60*m) (small : ∀ S, nullity d e S ≤ 240*m)
    {ι : Type} [Fintype ι] [DecidableEq ι] (E : QIT.Ensemble ι (Survival.Rows b k)) :
    (twirlState U ⊤ E.cqState).vonNeumann ≤
      (∑ g, weight d g * (twirlState U (erase d g) E.cqState).vonNeumann) + 180*m := by
  let f (x : ι) (g : Flag d) :=
    (twirlState U (erase d g) ((E.states x).reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann
  let q (x : ι) : ℝ := E.probs x
  have one : ∑ x, q x = 1 := by unfold q; exact_mod_cast E.weights_sum
  let L := ((b*k : ℕ) : ℝ) - 180*m
  have h (x) : L ≤ ∑ g, weight d g * f x g :=
    reference_ordinary d e U act ((E.states x).reindex (Equiv.uniqueProd _ Unit).symm) m count small
  have cond : L ≤ ∑ g, weight d g * ∑ x, q x * f x g := by
    have avg := sum_le_sum (s := univ) fun x _ =>
      mul_le_mul_of_nonneg_left (h x) (show 0 ≤ q x from NNReal.coe_nonneg _)
    rw [← sum_mul, one, one_mul] at avg
    refine le_trans avg (le_of_eq ?_)
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
  rw [(reference_ends d e U act E.cqState).2]
  have same (g) : (twirlState U (erase d g) E.cqState).vonNeumann =
      E.cqState.marginalA.vonNeumann + ∑ x, q x * f x g :=
    cq_twirl_entropy U (erase d g) E
  simp only [same, mul_add, sum_add_distrib, ← sum_mul, weight_sum, one_mul]
  unfold L at cond
  linarith only [cond]

end Noncomputability.Mask
end

/- Noncomputability.OutsideFlags -/
section
/-! # Marginals of the uniform flags on an array of ports -/

namespace Noncomputability.Mask
open Finset

/-- Restricting the flags along an injection preserves the product law. -/
theorem outside_flags {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {n m : ℕ} (j : Fin m → Fin n) (hj : Function.Injective j)
    (F : Flag (portWidths d m) → ℝ) :
    (∑ g, weight (portWidths d n) g * F (flagEquiv d m ((flagEquiv d n).symm g ∘ j))) =
      ∑ h, weight (portWidths d m) h * F h := by
  classical
  let C := {i // i ∉ Set.range j}
  let ports : Fin m ⊕ C ≃ Fin n :=
    ((Equiv.ofInjective j hj).sumCongr (Equiv.refl C)).trans (Equiv.sumCompl (· ∈ Set.range j))
  let split : Flag (portWidths d n) ≃ Flag (portWidths d m) × (C → Flag d) :=
    (flagEquiv d n).symm.trans <|
      (ports.symm.arrowCongr (Equiv.refl (Flag d))).trans <|
      (Equiv.sumArrowEquivProdArrow (Fin m) C (Flag d)).trans <|
      (flagEquiv d m).prodCongr (Equiv.refl _)
  have raw : ∑ g, F (flagEquiv d m ((flagEquiv d n).symm g ∘ j)) =
      (Fintype.card (C → Flag d) : ℝ) * ∑ h, F h := by
    have h := split.sum_comp fun z => F z.1
    rw [Fintype.sum_prod_type] at h
    simpa only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] using! h
  simp only [weight, ← mul_sum, raw, Fintype.card_congr split, Fintype.card_prod, Nat.cast_mul]
  have hrest : (Fintype.card (C → Flag d) : ℝ) ≠ 0 := by positivity
  field_simp

end Noncomputability.Mask
end

/- Noncomputability.OutsideCost -/
section
/-! # The outside-mask estimate in coordinates with a diagonal first register -/
namespace Noncomputability.Mask
open RealPauli ReferencePurity Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Keep any m of the n ordinary masks, indexed by the injection j.
The input to those ports may be arbitrarily correlated with the
classical register and across all m ports. -/
theorem outside_cost {Ω : Type} [Fintype Ω] [DecidableEq Ω] (d : Ω → ℕ)
    {b : ℕ} (e : Label d ≃+ Survival.Label b 1)
    (count : Fintype.card Ω = 60) (small : ∀ S, nullity d e S ≤ 240)
    {n m : ℕ} (j : Fin m → Fin n) (hj : Function.Injective j)
    (U : Dual (portWidths d m) → unitary (Register (b*m) 1))
    (act : ActsBySigns (portWidths d m) (flatEquiv d e m) U)
    {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : QIT.State (ι × Survival.Rows (b*m) 1))
    (diag : ∀ i k, i ≠ k → block ρ.matrix i k = 0) :
    (twirlState U ⊤ ρ).vonNeumann ≤
      (∑ g, weight (portWidths d n) g *
        (twirlState U (erase (portWidths d m)
          (flagEquiv d m ((flagEquiv d n).symm g ∘ j))) ρ).vonNeumann) + 180*m := by
  obtain ⟨E,rfl⟩ := ensemble_of_diagonal ρ diag
  have hc : Fintype.card (Fin m × Ω) = 60*m := by
    rw [Fintype.card_prod, Fintype.card_fin, count, Nat.mul_comm]
  rw [outside_flags d j hj (fun h =>
    (twirlState U (erase (portWidths d m) h) E.cqState).vonNeumann)]
  exact classical_cost (portWidths d m) (flatEquiv d e m) U act m hc (flat_small d e small m) E

end Noncomputability.Mask
end

/- Noncomputability.Outside -/
section
/-! # Removing the ordinary masks outside a selected set of ports -/
namespace Noncomputability.Layout
open Nonadditivity Graph RealPauli ReferencePurity Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem Ports.outside {b : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (n : ℕ) (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (act : Mask.ActsBySigns (Mask.portWidths (widths b) n)
      (Mask.flatEquiv (widths b) (physical C.control C.helper) n) A)
    (S : Finset (Fin n)) (ρ : QIT.State (Survival.Rows (total b*n) 1)) :
    let d := widths b
    let K := Mask.erase d (C.R 0) ⊔ Mask.erase d (C.R 1) ⊔ Mask.erase d (C.R 2)
    let F := fun H => (twirlState A H (ρ.reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann
    F (Mask.bundle d (fun j : Fin n => if j ∈ S then K else ⊤)) ≤
      (∑ g, Mask.weight (Mask.portWidths d n) g * F (Mask.joinedNoise d n C.R g S)) +
        180 * ((n - S.card : ℕ) : ℝ) := by
  intro d K F
  obtain ⟨s,hs,hr⟩ := Mask.port_partition S
  have hl (i) : s (.inl i) ∈ S := by rw [hs]; exact (S.equivFin.symm i).property
  let m := n-S.card
  let j (i : Fin m) := s (.inr i)
  have hj : Function.Injective j := fun _ _ he => Sum.inr.inj (s.injective he)
  let e := physical C.control C.helper
  obtain ⟨U,hU⟩ := Mask.displacements (Mask.portWidths d m) (Mask.flatEquiv d e m)
  obtain ⟨σ,hσ,ent⟩ := Mask.sector_reduction d e s (fun _ => K) A act U hU
    (common_commutes C.control C.helper C.R valid.retained S.card)
    (ρ.reindex (Equiv.uniqueProd _ Unit).symm)
  have full : F (Mask.bundle d (fun i : Fin n => if i ∈ S then K else ⊤)) =
      (twirlState U ⊤ σ).vonNeumann := by
    have h := ent (fun i : Fin n => if i ∈ S then K else ⊤) (by simp [hl])
    have top : (fun t => if s (.inr t) ∈ S then K else ⊤) = ⊤ := funext fun i => if_neg (hr i)
    rw [top, Mask.bundle_top] at h
    exact h
  have ordinary (g) : F (Mask.joinedNoise d n C.R g S) =
      (twirlState U (Mask.erase (Mask.portWidths d m)
        (Mask.flagEquiv d m ((Mask.flagEquiv d n).symm g ∘ j))) σ).vonNeumann := by
    let G := fun i => Mask.erase d ((Mask.flagEquiv d n).symm g i)
    have h := ent (Switching.patch G (fun _ => K) S) (by simp [Switching.patch, hl])
    have right : (fun t => Switching.patch G (fun _ => K) S (s (.inr t))) =
        (fun t => Mask.erase d (((Mask.flagEquiv d n).symm g ∘ j) t)) :=
      funext fun i => if_neg (hr i)
    rw [right, Mask.bundle_erase] at h
    exact h
  rw [full]
  simp_rw [ordinary]
  exact Mask.outside_cost d e (by simp [Site]) (fun S => (valid.small S).le.trans (by decide))
    j hj U hU σ hσ

end Noncomputability.Layout
end

/- Noncomputability.OutsideAverage -/
section
/-! # Averaging the entropy cost on the ports outside the selected set -/

namespace Noncomputability.Switching
open Finset

private theorem average_comm {A B : Type} [Fintype A] [Fintype B]
    (u : A → ℝ) (v : B → ℝ) (f : A → B → ℝ) :
    (∑ a, u a * ∑ b, v b * f a b) = ∑ b, v b * ∑ a, u a * f a b := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- A common selection probability suffices to average the outside cost.
The inner coefficients r need no sign or normalization hypotheses. -/
theorem outside_average {n : ℕ} {p : ℝ} (w : Law n p) {ι G : Type} [Fintype ι] [Fintype G]
    (q : ι → ℝ) (hq : ∀ x, 0 ≤ q x) (one : ∑ x, q x = 1) (r : G → ℝ)
    (D b : ℝ) (H : ι → Finset (Fin n) → ℝ) (F : ι → G → Finset (Fin n) → ℝ)
    (cost : ∀ x S, H x S + (D - b * S.card) ≤
      (∑ g, r g * F x g S) + 180 * ((n - S.card : ℕ) : ℝ)) :
    D - (∑ x, q x * ∑ g, r g * ∑ S, w.mass S * F x g S) - 180*(1-p)*n ≤
      ∑ S, w.mass S * (b * S.card - ∑ x, q x * H x S) := by
  have size : (∑ S, w.mass S * S.card) = p * n := by
    calc
      _ = ∑ S, ∑ i : Fin n, if i ∈ S then w.mass S else 0 := by
        refine sum_congr rfl fun S _ => ?_
        simp [mul_comm]
      _ = _ := by rw [sum_comm]; simp [w.marginal, mul_comm]
  let C (S : Finset (Fin n)) := 180 * ((n : ℝ) - S.card)
  have outside : (∑ S, w.mass S * C S) = 180*(1-p)*n := by
    unfold C
    simp only [mul_left_comm (w.mass _) 180, ← mul_sum]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, w.one, one_mul, size]
    ring
  have avg (S : Finset (Fin n)) :
      D - (∑ x, q x * ∑ g, r g * F x g S) - C S ≤ b * S.card - ∑ x, q x * H x S := by
    have card : S.card ≤ n := by simpa using card_le_univ S
    have h := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (cost x S) (hq x)
    simp only [Nat.cast_sub card, mul_add, sum_add_distrib, ← sum_mul, one, one_mul] at h
    unfold C
    linarith only [h]
  have swap : (∑ S, w.mass S * ∑ x, q x * ∑ g, r g * F x g S) =
      ∑ x, q x * ∑ g, r g * ∑ S, w.mass S * F x g S := by
    rw [average_comm w.mass q (fun S x => ∑ g, r g * F x g S)]
    exact sum_congr rfl fun x _ => congrArg (q x * ·)
      (average_comm w.mass r (fun S g => F x g S))
  calc
    _ = ∑ S, w.mass S * (D - (∑ x, q x * ∑ g, r g * F x g S) - C S) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, w.one, one_mul, swap, outside]
    _ ≤ _ := sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (avg S) (w.nonneg S)

end Noncomputability.Switching
end

/- Noncomputability.Exposure -/
section
/-! # Equation (7) before the use of the first readout estimates -/
namespace Noncomputability.Layout.Ports
open Graph RealPauli ReferencePurity Switching Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {b n : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p) (hp : 0 ≤ p) (hp1 : p ≤ 1)

include valid hp hp1

/-- Replacing the ordinary masks by the marginal of the classical array
costs at most 180 bits per unselected port, also after conditioning. -/
theorem exposure_cost
    (A : Mask.Dual (Mask.portWidths (widths b) n) → unitary (Register (total b*n) 1))
    (act : Mask.ActsBySigns (Mask.portWidths (widths b) n)
      (Mask.flatEquiv (widths b) (physical C.control C.helper) n) A)
    {ι : Type} [Fintype ι] (E : QIT.Ensemble ι (Survival.Rows (total b*n) 1)) :
    ((total b*n : ℕ) : ℝ) - (∑ x, (E.probs x : ℝ) *
      Mask.joinedEntropy (widths b) n p C.R A (E.states x)) - 180*(1-p)*n ≤ C.exposed p E := by
  obtain ⟨w,hw⟩ := independent_law n p hp hp1
  let F (x : ι) (g : Mask.Flag (Mask.portWidths (widths b) n)) (S : Finset (Fin n)) :=
    (twirlState A (Mask.joinedNoise (widths b) n C.R g S)
      ((E.states x).reindex (Equiv.uniqueProd _ Unit).symm)).vonNeumann
  have cost (x : ι) (S : Finset (Fin n)) :
      Control.bits (C.restricted (E.states x) S) + (((total b*n : ℕ) : ℝ) - b*S.card) ≤
      (∑ g, Mask.weight (Mask.portWidths (widths b) n) g * F x g S) +
        180 * ((n-S.card : ℕ) : ℝ) :=
    (C.restricted_entropy p valid A act S (E.states x)).symm.le.trans
      (C.outside p valid n A act S (E.states x))
  have h := outside_average w (fun x => (E.probs x : ℝ)) (fun _ => NNReal.coe_nonneg _)
    (by exact_mod_cast E.weights_sum) (Mask.weight (Mask.portWidths (widths b) n))
    ((total b*n : ℕ) : ℝ) b (fun x S => Control.bits (C.restricted (E.states x) S)) F cost
  simp only [hw] at h
  exact h

/-- Every finite ensemble of joint inputs satisfies the explicit
three-term information bound for the exposed coordinates. -/
theorem array_information {ι : Type} [Fintype ι] [DecidableEq ι]
    (E : QIT.Ensemble ι (Survival.Rows (total b*n) 1)) :
    let Δ := ((total b*n : ℕ) : ℝ) - E.averageState.vonNeumann
    let I := C.meanOutput n E.averageState - ∑ x, (E.probs x : ℝ) * C.meanOutput n (E.states x)
    let H := -(∑ x, QIT.xlog2 (E.probs x : ℝ))
    3*I - 2*p*(Δ+H) - 540*(1-p)*n ≤ C.exposed p E := by
  obtain ⟨A,act,_,_,_,est⟩ := C.information p valid hp hp1 n
  have cycle := (est ι E).2
  have cost := C.exposure_cost p valid hp hp1 A act E
  dsimp only
  linarith only [cycle, cost]

end Noncomputability.Layout.Ports
end

/- Noncomputability.EffectiveArray -/
section
/-! # Equation (7) with an explicit error term for the computed channels -/
namespace Noncomputability.Layout
open Nonadditivity Channels Graph FlagEntropy Switching RealPauli Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private theorem mean_loss {n : ℕ} {p : ℝ} (w : Law n p) {T : Type} [Fintype T]
    (q : T → ℝ) (nonneg : ∀ t, 0 ≤ q t) (one : ∑ t, q t = 1)
    (J Y : T → Finset (Fin n) → ℝ) (c : ℝ) (h : ∀ t S, J t S - c ≤ Y t S) :
    (∑ t, q t * ∑ S, w.mass S * J t S) - c ≤ ∑ t, q t * ∑ S, w.mass S * Y t S := by
  have step (t) := sum_le_sum (s := univ) fun S _ =>
    mul_le_mul_of_nonneg_left (h t S) (w.nonneg S)
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, w.one, one_mul] at step
  have avg := sum_le_sum (s := univ) fun t _ => mul_le_mul_of_nonneg_left (step t) (nonneg t)
  simpa only [mul_sub, sum_sub_distrib, ← sum_mul, one, one_mul] using avg

theorem Ports.array {b : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p) (hp : 0 ≤ p)
    (small : p ≤ 1/(20*(1+17090328))) (readout : C.ReadoutEstimate p) : C.ArrayEstimate p := by
  intro n d e
  obtain ⟨A,J,hA,hJ,blocks,tensor,main⟩ := readout n
  refine ⟨A,J,hA,hJ,blocks,tensor,?_⟩
  intro v hv up w T D B ι _ _ _ _ _ _ _ r ρ Δ H K f V M g Ξ checks
  obtain ⟨many,switched,deficit,read,joined⟩ := main v hv up w T D B ι r checks
  refine ⟨many,switched,deficit,read,joined,?_⟩
  have step : r.mean w (r.joined C p J) - 180*(1-p)*n ≤
      r.mean w (fun t S => C.exposed p (r.input t S)) :=
    mean_loss w r.q r.nonneg r.one (r.joined C p J) _ _ fun t S =>
      C.exposure_cost p valid hp (small.trans (by norm_num)) J hJ (r.input t S)
  have bound : 180*(1-p)*n ≤ 23*Ξ := by
    linarith only [show 8*(n : ℝ) ≤ Ξ from many, mul_nonneg hp (Nat.cast_nonneg (α := ℝ) n),
      Nat.cast_nonneg (α := ℝ) n]
  have prev : p*M - (18*17090328+109)*Ξ ≤ r.mean w (r.joined C p J) := joined
  linarith only [prev, bound, step]

theorem effective_array {α : Type} [Primcodable α] {b : α → ℕ} (hb : Primrec b)
    (p : α → Fraction) (hp : Primrec p)
    (range : ∀ t, (p t).val ∈ Set.Icc (0 : ℝ) (1/(20*(1+17090328)))) :
    ∃ (k : α → ℕ) (s₁ s₂ s₃ : α → MatrixCode),
      Primrec k ∧ Primrec s₁ ∧ Primrec s₂ ∧ Primrec s₃ ∧
      ∀ t, 8 ≤ b t → ∃ C : Ports (b t), C.Valid (p t).val ∧
        C.DescribedBy (k t) (s₁ t) (s₂ t) (s₃ t) ∧ C.Information (p t).val ∧
        C.Bounds (p t).val ∧ C.ArrayEstimate (p t).val := by
  obtain ⟨k,s₁,s₂,s₃,hk,h₁,h₂,h₃,h⟩ := effective_readout hb p hp range
  refine ⟨k,s₁,s₂,s₃,hk,h₁,h₂,h₃,fun t ht => ?_⟩
  obtain ⟨C,v,desc,info,bnd,read⟩ := h t ht
  exact ⟨C,v,desc,info,bnd,C.array _ v (range t).1 (range t).2 read⟩

end Noncomputability.Layout
end

/- Noncomputability.ObservedArray -/
section
/-! # The exposed deficit from one common measurement and local entropy identities -/
namespace Noncomputability.Layout
open Nonadditivity Channels FlagEntropy Graph Control Sharing Switching RealPauli Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000

/-- The data processing step uses the same profile that enters the
preactivation estimate. No classicality of the side register is required. -/
theorem Readouts.local_extra {b n : ℕ} {T D B ι : Type}
    [Fintype T] [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Fintype ι]
    (R : Readouts b n T D B ι) (C : Ports b) (f : Finset (Fin n × Site) → ℝ)
    (h : R.LocalReadout C f) (c : ℝ)
    (slack : ∀ U V, Disjoint U V → f U + f V - f (U ∪ V) - f ∅ ≤ c) (t : T) (S : Finset (Fin n)) :
    R.loss t S - (R.bits t S - R.labelEntropy t S) ≤ R.info C t S + c := by
  obtain ⟨U,V,disj,A,P,Q,W,_,_,_,_,_,_,_,_,ω,Φ,cost,label,cond,second⟩ := h t S
  have step := readout_extra ω Φ
  dsimp only at step
  rw [second, cost, label, cond] at step
  linarith only [step, slack U V disj]

/-- Fix the displacement representation before choosing the joint input.
All the reports are functions of a single first array. After identifying
the local entropies, the estimates concern the actual exposed symbols. -/
theorem Ports.observed_array {b : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (hp : 0 ≤ p) (small : p ≤ 1/(20*(1+17090328))) (n : ℕ) :
    let d := Mask.portWidths (widths b) n
    let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
    ∃ A : Mask.Dual d → unitary (Register (total b*n) 1), Mask.ActsBySigns d e A ∧
      Mask.BlockAction C.switched C.T (widths b) n id
        (fun u => ∏ j, Mask.switchWeight (widths b) p (u j))
        (fun u => Mask.erase d (Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u))) A ∧
      ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
        (T D B : Type) [Fintype T] [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
        (q : T → ℝ) (_ : ∀ t, 0 ≤ q t) (_ : ∑ t, q t = 1)
        (r : T → Fin n → ℕ) (h : ∀ t i, Word b →+ Word (r t i))
        (_ : ∀ t i, Function.Surjective (h t i)) (side : T → QIT.State ((Fin n → D) × B)),
        let ρ := toState (pureState v hv)
        let Δ := ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann
        let f := Mask.switchProfile (widths b) n p C.R A ρ
        ∃ (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
          (R : Readouts b n T D B (Survival.Rows b n)), C.Reads ρ E ∧
          R.q = q ∧ R.width = (fun t i => (r t i : ℝ)) ∧ R.state = side ∧
          (∀ t S, ∃ g, Reports E (R.input t S) g ∧
            ∀ x y, g x = g y ↔ ∀ i ∈ S, h t i (x i) = h t i (y i)) ∧
          ∀ (up : Law n (3/5)) (w : Law n p), R.LocalReadout C f →
            let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Site))
            let M := p * (∑ t, q t * ∑ i, (r t i : ℝ))
            let Ξ := V + p*M - R.mean w R.loss + 246*n
            8*(n : ℝ) ≤ Ξ ∧ 9*Δ ≤ 50*17090328*Ξ ∧
              p*M - (6*17090328+21)*Ξ ≤ R.mean w (R.info C) ∧
              p*M - (18*17090328+132)*Ξ ≤ R.mean w (fun t S => C.exposed p (R.input t S)) := by
  intro d e
  have hp1 : p ≤ 1 := small.trans (by norm_num)
  have read := C.readout p hp small (C.bounds p hp small valid) (C.information p valid hp hp1)
  obtain ⟨A,J,hA,hJ,blocks,_,est⟩ := C.array p valid hp small read n
  refine ⟨A,hA,blocks,?_⟩
  intro v hv T D B _ _ _ _ _ q nonneg one r h onto side ρ Δ f
  obtain ⟨E,R,first,prob,width,state,common,_,_,_,conditions⟩ :=
    C.observation_family p valid v hv q nonneg one r h onto side
  refine ⟨E,R,first,prob,width,state,common,?_⟩
  intro up w link
  have nulls := fun S => (valid.small S).le.trans (by decide : 162 ≤ 240)
  obtain ⟨_,_,slack⟩ := Mask.switch_slack (widths b) n p hp hp1 C.R e A hA
    (by simp [Site]) (Mask.flat_small (widths b) (physical C.control C.helper) nulls n) v hv
  simp only [Nat.mul_one] at slack
  have checks := conditions _ (R.local_extra C f link _ slack)
  obtain ⟨many,_,deficit,info,_,arr⟩ := est v hv up w T D B _ R checks
  rw [← prob]
  simp only [width] at many deficit info arr
  exact ⟨many,deficit,info,arr⟩

end Noncomputability.Layout
end

/- Noncomputability.ReadoutWidth -/
section
/-! # Mean number of reported bits from raw words and hashes -/

namespace Noncomputability.Switching
open Finset

/-- Raw reports retain the whole word and hashes retain half. Their
one-port frequencies determine the expected width for the full array. -/
theorem readout_width {n b : ℕ} (even : 2 ∣ b) {T : Type} [Fintype T]
    (q : T → ℝ) (raw hash : T → Finset (Fin n)) (disj : ∀ t, Disjoint (raw t) (hash t))
    (freqR : ∀ i, (∑ t, if i ∈ raw t then q t else 0) = (2 : ℝ)^(-60 : ℤ)/5)
    (freqH : ∀ i, (∑ t, if i ∈ hash t then q t else 0) = (2 : ℝ)^(-60 : ℤ)/5)
    (p : ℝ) :
    p * (∑ t, q t * ∑ i, ((if i ∈ raw t then b else if i ∈ hash t then b/2 else 0 : ℕ) : ℝ)) =
      (p*(2:ℝ)^(-60 : ℤ)/5 + p*(2:ℝ)^(-60 : ℤ)/5/2) * n * b := by
  let width (t : T) (i : Fin n) : ℝ :=
    ((if i ∈ raw t then b else if i ∈ hash t then b/2 else 0 : ℕ) : ℝ)
  have half : ((b / 2 : ℕ) : ℝ) = (b : ℝ) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    exact_mod_cast Nat.div_mul_cancel even
  have term (t i) : q t * width t i =
      (if i ∈ raw t then q t else 0) * b + (if i ∈ hash t then q t else 0) * ((b : ℝ) / 2) := by
    by_cases hr : i ∈ raw t
    · have nh : i ∉ hash t := disjoint_left.mp (disj t) hr
      simp [width, hr, nh]
    · by_cases hh : i ∈ hash t <;> simp [width, hr, hh, half]
  have swap : (∑ t, q t * ∑ i, width t i) = ∑ i, ∑ t, q t * width t i := by
    simp only [mul_sum]
    rw [sum_comm]
  change p * (∑ t, q t * ∑ i, width t i) = _
  rw [swap]
  simp only [term, sum_add_distrib, ← sum_mul, freqR, freqH, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end Noncomputability.Switching
end

/- Noncomputability.RawHash -/
section
/-! # Equation (7) for the raw and hash assignment law

The local entropy identities are the remaining hypothesis. The distribution
of the reports, their widths and the common joint array are constructed here.
-/
namespace Noncomputability.Switching
open Finset

theorem mean_report {b n : ℕ} (even : 2 ∣ b) (up : Law n (3/5)) (p : ℝ) :
    p * (∑ t : Assignment b n, assignmentMass up t * ∑ i, (reportWidth t i : ℝ)) =
      meanFraction p * n * b := by
  have freq := (assignment_law b up).2.2
  exact readout_width even (assignmentMass up) (assigned true) (assigned false)
    assigned_disjoint (freq true) (freq false) p

end Noncomputability.Switching

namespace Noncomputability.Layout
open Nonadditivity Channels FlagEntropy Graph Control Sharing Switching RealPauli Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 3400000

theorem Ports.raw_hash_array {b : ℕ} (C : Ports b) (p : ℝ) (valid : C.Valid p)
    (hp : 0 ≤ p) (small : p ≤ 1/(20*(1+17090328))) (even : 2 ∣ b) (n : ℕ) :
    let d := Mask.portWidths (widths b) n
    let e := Mask.flatEquiv (widths b) (physical C.control C.helper) n
    ∃ A : Mask.Dual d → unitary (Register (total b*n) 1), Mask.ActsBySigns d e A ∧
      Mask.BlockAction C.switched C.T (widths b) n id
        (fun u => ∏ j, Mask.switchWeight (widths b) p (u j))
        (fun u => Mask.erase d (Mask.flagEquiv (widths b) n (Mask.choice (widths b) C.R ∘ u))) A ∧
      ∀ (v : Mask.PairRows (total b*n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
        (up : Law n (3/5)) (D B : Type) [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B]
        (side : Assignment b n → QIT.State ((Fin n → D) × B)),
        let ρ := toState (pureState v hv)
        let Δ := ((total b*n : ℕ) : ℝ) - ρ.marginalA.vonNeumann
        let f := Mask.switchProfile (widths b) n p C.R A ρ
        ∃ (E : QIT.Ensemble (Survival.Rows b n) (PortWord b n))
          (R : Readouts b n (Assignment b n) D B (Survival.Rows b n)), C.Reads ρ E ∧
          R.q = assignmentMass up ∧ R.width = (fun t i => (reportWidth t i : ℝ)) ∧ R.state = side ∧
          (∀ t S, ∃ g, Reports E (R.input t S) g ∧ ∀ x y, g x = g y ↔ ∀ i ∈ S,
            (i ∈ assigned true t → x i = y i) ∧
            (i ∈ assigned false t → (t.2.2.2 i).map (x i) = (t.2.2.2 i).map (y i))) ∧
          ∀ w : Law n p, R.LocalReadout C f →
            let V := (∑ S, ∑ U, up.mass U * f (S ∪ (U ×ˢ univ))) / Fintype.card (Finset (Fin n × Site))
            let M := meanFraction p * n * b
            let Ξ := V + p*M - R.mean w R.loss + 246*n
            8*(n : ℝ) ≤ Ξ ∧ 9*Δ ≤ 50*17090328*Ξ ∧
              p*M - (6*17090328+21)*Ξ ≤ R.mean w (R.info C) ∧
              p*M - (18*17090328+132)*Ξ ≤ R.mean w (fun t S => C.exposed p (R.input t S)) := by
  intro d e
  obtain ⟨A,act,blocks,est⟩ := C.observed_array p valid hp small n
  refine ⟨A,act,blocks,?_⟩
  intro v hv up D B _ _ _ _ side ρ Δ f
  obtain ⟨pos,one,_⟩ := assignment_law b up
  obtain ⟨E,R,read,prob,width,state,common,main⟩ := est v hv (Assignment b n) D B
    (assignmentMass up) pos one reportWidth reportMap report_surjective side
  refine ⟨E,R,read,prob,width,state,?_,?_⟩
  · intro t S
    obtain ⟨g,report,fibers⟩ := common t S
    exact ⟨g,report,fun x y => (fibers x y).trans
      (forall_congr' fun i => forall_congr' fun _ => report_fibers t i (x i) (y i))⟩
  · intro w link
    have result := main up w link
    dsimp only at result
    rw [mean_report even up p] at result
    exact result

end Noncomputability.Layout
end

/- Noncomputability.RemovedMean -/
section
/-! # Mean number of removed ports and mean width of the reports -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Switching Finset
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem removed_mean {b n : ℕ} {p : ℝ} (up : Switching.Law n (3/5))
    (act : Switching.Law n p) :
    (∑ t : Assignment b n, assignmentMass up t * ∑ S, act.mass S *
      ((univ.filter fun i => (draw t S i).1 ≠ none).card : ℝ)) =
      (rawRate p + rawRate p) * n := by
  let f (t : Assignment b n) (S : Finset (Fin n)) (i : Fin n) :=
    (if (draw t S i).1 = some true then assignmentMass up t * act.mass S else 0) +
    (if (draw t S i).1 = some false then assignmentMass up t * act.mass S else 0)
  have count (t : Assignment b n) (S : Finset (Fin n)) :
      assignmentMass up t * (act.mass S *
        ((univ.filter fun i => (draw t S i).1 ≠ none).card : ℝ)) = ∑ i, f t S i := by
    rw [← sum_boole, ← mul_assoc, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rcases he : (draw t S i).1 with _ | (_ | _) <;> simp [f, he]
  have rate (i : Fin n) : (∑ t, ∑ S, f t S i) = rawRate p + rawRate p := by
    simp only [f, sum_add_distrib, BellDraw.report_rate]
  simp only [mul_sum, count]
  simp_rw [show ∀ t, (∑ S, ∑ i, f t S i) = ∑ i, ∑ S, f t S i from fun _ => sum_comm]
  rw [sum_comm]
  simp only [rate, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem readout_mean {b n : ℕ} {p : ℝ} (even : 2 ∣ b)
    (up : Switching.Law n (3/5)) (act : Switching.Law n p) :
    (∑ t : Assignment b n, assignmentMass up t * ∑ S, act.mass S *
      ∑ i ∈ S, (reportWidth t i : ℝ)) =
      Switching.meanFraction p * n * b := by
  have split (t : Assignment b n) (S : Finset (Fin n)) :
      act.mass S * (∑ i ∈ S, (reportWidth t i : ℝ)) =
        ∑ i, (if i ∈ S then act.mass S else 0) * (reportWidth t i : ℝ) := by
    simp only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]
  have width (t : Assignment b n) :
      (∑ S, act.mass S * ∑ i ∈ S, (reportWidth t i : ℝ)) =
        p * ∑ i, (reportWidth t i : ℝ) := by
    simp_rw [split]
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun i _ => by rw [← sum_mul, act.marginal]
  simp_rw [width, mul_left_comm _ p]
  rw [← mul_sum, Switching.mean_report even up p]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.SwitchAssembly -/
section
/-! # The joint law and the flag chosen by each switch -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ} {p : ℝ}

private def assembly (b n : ℕ) :
    Masks n × Extra b n ≃ (Fin n → Mask.SwitchFlag (Graph.widths b)) where
  toFun := assembleSwitch
  invFun u := (univ.filter fun i => (u i).1.1, fun i => ((u i).1.2,(u i).2))
  left_inv z := by
    refine Prod.ext ?_ rfl
    ext i
    simp [assembleSwitch]
  right_inv u := by
    funext i
    simp [assembleSwitch]

theorem switch_extra (sw : Switching.Law n p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) :
    law (fun z : Masks n × Extra b n => sw.mass z.1 * extraMass z.2) assembleSwitch =
      fun u => ∏ j, Mask.switchWeight (Graph.widths b) p (u j) := by
  funext u
  obtain ⟨z, rfl⟩ := (assembly b n).surjective u
  rw [law, sum_eq_single_of_mem z (mem_univ _)]
  · rw [if_pos (show assembleSwitch z = assembly b n z from rfl), hs, extraMass, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [assembly, Equiv.coe_fn_mk, assembleSwitch, Mask.switchWeight, decide_eq_true_eq]
    ring
  · intro v _ hv
    exact if_neg (fun e => hv ((assembly b n).injective e))

theorem picked_switch (C : Layout.Ports b) (ω : BellDraw b n) (u : Extra b n) :
    picked C ω u = Mask.choice (Graph.widths b) C.R ∘ assembleSwitch (BellDraw.switches ω, u) := by
  funext i
  simp [picked, Mask.choice, assembleSwitch]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.BellMode -/
section
/-! # The product law of retained, activated and switched ports -/

noncomputable section
namespace Noncomputability.Sampling.Pivot.BellDraw
open Graph Switching Finset
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 32768

variable {b n : ℕ}

/-- Fair set, upgrade, report type, hash and activation. -/
private abbrev Trial (b : ℕ) := (Finset Site × Bool × Bool × Hash b) × Bool

private def result (z : Trial b) : Mode :=
  if z.1.2.1 = true ∨ .inr () ∈ z.1.1 then .inr ()
  else .inl (if z.2 = true ∧ z.1.2.1 = false ∧ z.1.1 = ∅ then some z.1.2.2.1 else none)

private def weight (p : ℝ) (z : Trial b) : ℝ :=
  (if z.1.2.1 then (3:ℝ)/5 else 1-3/5) / Fintype.card (Finset Site) /
    2 / Fintype.card (Hash b) * (if z.2 then p else 1-p)

/-- Pair a fair subset with its complement. Only the empty subset,
with no upgrade, can contribute an activation. -/
private theorem single_mode (b : ℕ) (p : ℝ) (f : Mode → ℝ) :
    (∑ z : Trial b, weight p z * f (result z)) =
      ∑ t, modeMass (4/5) (rawRate p) (rawRate p) t * f t := by
  letI := hash_nonempty b
  let e : (Hash b × Finset Site × Bool × Bool × Bool) ≃ Trial b :=
    ⟨fun ⟨h,T,c,a,s⟩ => ((T,c,a,h),s), fun ⟨⟨T,c,a,h⟩,s⟩ => (h,T,c,a,s),
      fun _ => rfl, fun _ => rfl⟩
  let N := (Fintype.card (Hash b) : ℝ)
  let M := (Fintype.card (Finset Site) : ℝ)
  let base (T : Finset Site) :=
    ((3/5) * f (.inr ()) + (2/5) *
      (if .inr () ∈ T then f (.inr ()) else f (.inl none))) / M / N
  let extra := p / 5 / M / N *
    (f (.inl (some true)) + f (.inl (some false)) - 2 * f (.inl none))
  have part (h : Hash b) (T : Finset Site) :
      (∑ z : Bool × Bool × Bool, weight p (e (h,T,z)) * f (result (e (h,T,z)))) =
        base T + if T = ∅ then extra else 0 := by
    by_cases ht : T = ∅
    · subst T
      simp [Fintype.sum_prod_type, e, weight, result, base, extra, M, N]
      ring
    · by_cases kept : (Sum.inr () : Site) ∈ T <;>
        simp [Fintype.sum_prod_type, e, weight, result, base, M, N, ht, kept] <;>
        ring
  let avg := ((4/5) * f (.inr ()) + (1/5) * f (.inl none)) / N
  have paired (T : Finset Site) : base T + base Tᶜ = 2 * avg / M := by
    by_cases kept : (Sum.inr () : Site) ∈ T <;>
      simp [base, avg, kept] <;> ring
  have mean : ∑ T, base T = avg := by
    let c : Finset Site ≃ Finset Site := ⟨fun T => Tᶜ, fun T => Tᶜ, compl_compl, compl_compl⟩
    have both : (∑ T, base T) + (∑ T, base T) = 2 * avg := by
      conv_lhs => rhs; rw [← c.sum_comp base]
      rw [← sum_add_distrib]
      refine (sum_congr rfl fun T _ => paired T).trans ?_
      rw [sum_const, card_univ, nsmul_eq_mul]
      unfold M
      field_simp
    linarith only [both]
  have byHash (h : Hash b) :
      (∑ z : Finset Site × Bool × Bool × Bool, weight p (e (h,z)) * f (result (e (h,z)))) =
        avg + extra := by
    rw [Fintype.sum_prod_type]
    simp_rw [part]
    rw [sum_add_distrib, mean, Fintype.sum_ite_eq']
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [byHash]
  rw [sum_const, card_univ, nsmul_eq_mul]
  have sites : Fintype.card Site = 60 := by simp [Site]
  simp [Fintype.sum_sum_type, Fintype.sum_option, modeMass,
    avg, extra, M, N, rawRate, sites]
  field_simp
  ring

private def indicators (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun S i := decide (i ∈ S)
  invFun x := univ.filter fun i => x i
  left_inv S := by ext i; simp
  right_inv x := by funext i; simp

private def pairArrays {A B X Y : Type} (e : A ≃ (Fin n → X)) (f : B ≃ (Fin n → Y)) :
    A × B ≃ (Fin n → X × Y) :=
  (e.prodCongr f).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm

private def trials (b n : ℕ) : Assignment b n × Finset (Fin n) ≃ (Fin n → Trial b) :=
  pairArrays (pairArrays (Equiv.ofBijective _ (Mask.portSet_bijective (Ω := Site) n))
    (pairArrays (indicators n) (pairArrays (Equiv.refl _) (Equiv.refl _)))) (indicators n)

private theorem trials_result (t : Assignment b n) (S : Finset (Fin n)) (i : Fin n) :
    result (trials b n (t,S) i) = modeX (t,S,∅) i := by
  have empty : Mask.portSet t.1 i = ∅ ↔ ∀ j, (i,j) ∉ t.1 := by
    simp only [eq_empty_iff_forall_notMem, Mask.mem_portSet]
  change result ((Mask.portSet t.1 i, decide (i ∈ t.2.1), t.2.2.1 i, t.2.2.2 i),
    decide (i ∈ S)) = _
  simp only [result, modeX, mask, firstMask, report, Mask.mem_portSet, draw, assigned, mem_filter, mem_univ, true_and, and_true,
    decide_eq_true_eq, decide_eq_false_iff_not, empty]

section First
variable (p : ℝ) (up : Law n (3/5)) (w : Law n p)
  (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
  (hw : ∀ S, w.mass S = ∏ j, if j ∈ S then p else 1-p)
include hu hw

private theorem trials_mass (t : Assignment b n) (S : Finset (Fin n)) :
    (∏ i, weight p (trials b n (t,S) i)) = assignmentMass up t * w.mass S := by
  have count : Fintype.card (Finset (Fin n × Site)) = Fintype.card (Finset Site) ^ n := by
    rw [Fintype.card_congr (Equiv.ofBijective _ (Mask.portSet_bijective (Ω := Site) n)),
      Fintype.card_fun, Fintype.card_fin]
  change (∏ i, weight p ((Mask.portSet t.1 i, decide (i ∈ t.2.1), t.2.2.1 i, t.2.2.2 i),
    decide (i ∈ S))) = _
  simp only [weight, assignmentMass, hu, hw, decide_eq_true_eq, prod_mul_distrib,
    prod_div_distrib, prod_const, card_univ, count, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]

private theorem first_product (b : ℕ) (f : Fin n → Mode → ℝ) :
    (∑ t : Assignment b n, assignmentMass up t *
      ∑ S, w.mass S * ∏ i, f i (modeX (t,S,∅) i)) =
      ∏ i, ∑ z, modeMass (4/5) (rawRate p) (rawRate p) z * f i z := by
  let F (i : Fin n) (z : Trial b) := weight p z * f i (result z)
  have single (i) : (∑ z : Trial b, F i z) =
      ∑ z, modeMass (4/5) (rawRate p) (rawRate p) z * f i z :=
    single_mode b p (f i)
  simp_rw [← single]
  conv_rhs => rw [Fintype.prod_sum F, ← (trials b n).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun S _ => ?_
  simp only [F, prod_mul_distrib, trials_mass p up w hu hw, trials_result, mul_assoc]
end First

private theorem second_product (p : ℝ) (sw : Switching.Law n p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) (g : Fin n → Mode → ℝ) :
    (∑ S, sw.mass S * ∏ j, g j (.inl (initialSecond S j))) =
      ∏ j, ∑ z, modeMass 0 p 0 z * g j z := by
  let G (j : Fin n) (x : Bool) :=
    (if x then p else 1-p) * g j (.inl (if x then some true else none))
  have single (j) : (∑ x : Bool, G j x) = ∑ z, modeMass 0 p 0 z * g j z := by
    simp [G, Fintype.sum_sum_type, Fintype.sum_option, modeMass]
    ring
  simp_rw [← single]
  rw [Fintype.prod_sum G, ← (indicators n).sum_comp]
  refine sum_congr rfl fun S _ => ?_
  simp only [G, indicators, Equiv.coe_fn_mk, prod_mul_distrib, decide_eq_true_eq, hs, initialSecond]

/-- Independent primitive choices give the product law of the two arrays.
A passive full word and an activated full word remain distinct. -/
theorem mode_product {n : ℕ} (b : ℕ) {p : ℝ}
    (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (f g : Fin n → Mode → ℝ) :
    (∑ ω : BellDraw b n, mass up act sw ω *
      ((∏ i, f i (modeX ω i)) * ∏ j, g j (modeY ω j))) =
    (∏ i, ∑ t, modeMass (4/5) (rawRate p) (rawRate p) t * f i t) *
      ∏ j, ∑ t, modeMass 0 p 0 t * g j t := by
  rw [← first_product p up act hu ha b f, ← second_product p sw hs g]
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type, mul_assoc, sum_mul, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun V _ => ?_
  simp only [mass, modeX, modeY, report, mask, secondWidth, switches]
  ring!

end Noncomputability.Sampling.Pivot.BellDraw
end
end

/- Noncomputability.ModeHash -/
section
namespace Noncomputability.Sampling.Pivot.BellDraw
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

/-- A weight that is invariant under arbitrary relabellings of a finite
coordinate has the same total mass on each fiber. -/
private theorem uniform_slice {X H : Type} [Fintype X] [Fintype H]
    [DecidableEq H] [Nonempty H] (w : X → ℝ) (h : X → H)
    (inv : ∀ e : Equiv.Perm H, ∃ s : Equiv.Perm X,
      (∀ x, w (s x) = w x) ∧ (∀ x, h (s x) = e (h x))) (u : H) :
    (∑ x, if h x = u then w x else 0) = (∑ x, w x) * (Fintype.card H : ℝ)⁻¹ := by
  let F (v : H) := ∑ x, if h x = v then w x else 0
  have same (v : H) : F v = F u := by
    obtain ⟨s, hw, hh⟩ := inv (Equiv.swap u v)
    unfold F
    rw [← Equiv.sum_comp s]
    apply sum_congr rfl
    intro x _
    have eq : Equiv.swap u v (h x) = v ↔ h x = u := by
      simpa using (Equiv.swap u v).injective.eq_iff (a := h x) (b := u)
    rw [hw, hh]
    simp only [eq]
  have total : (∑ v, F v) = ∑ x, w x := by
    unfold F
    rw [sum_comm]
    simp
  have nz : (Fintype.card H : ℝ) ≠ 0 := by positivity
  change F u = _
  rw [← total, sum_congr rfl (fun v _ => same v), sum_const, card_univ, nsmul_eq_mul]
  field_simp

private theorem row_indicator {n : ℕ} (x y : Fin n → Mode) :
    (∏ i, if x i = y i then (1:ℝ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem mode_hash_law {n : ℕ} (b : ℕ) {p : ℝ}
    (up : Switching.Law n (3/5)) (act sw : Switching.Law n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p) :
    law (mass up act sw) (fun ω : BellDraw b n => ((modeX ω,modeY ω),ω.1.2.2.2)) =
    fun z => ((∏ i, modeMass (4/5) (rawRate p) (rawRate p) (z.1.1 i)) *
      ∏ j, modeMass 0 p 0 (z.1.2 j)) * (Fintype.card (Fin n → Hash b) : ℝ)⁻¹ := by
  letI := hash_nonempty b
  funext obs
  obtain ⟨⟨x,y⟩,h⟩ := obs
  let w (ω : BellDraw b n) := if modeX ω = x ∧ modeY ω = y then mass up act sw ω else 0
  let H (ω : BellDraw b n) := ω.1.2.2.2
  have slice := uniform_slice w H (fun e => by
    let s : Equiv.Perm (BellDraw b n) := Equiv.prodCongr
      (Equiv.prodCongr (Equiv.refl _)
        (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) e)))
      (Equiv.refl _)
    exact ⟨s, fun _ => rfl, fun _ => rfl⟩) h
  have modes := mode_product b up act sw hu ha hs
    (fun i v => if v = x i then 1 else 0) (fun j v => if v = y j then 1 else 0)
  simp only [row_indicator, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq'] at modes
  have total : (∑ ω, w ω) = (∏ i, modeMass (4/5) (rawRate p) (rawRate p) (x i)) *
      ∏ j, modeMass 0 p 0 (y j) := by
    rw [← modes]
    refine sum_congr rfl fun ω _ => ?_
    by_cases hx : modeX ω = x <;> by_cases hy : modeY ω = y <;> simp [w, hx, hy]
  rw [total] at slice
  rw [← slice]
  unfold law
  refine sum_congr rfl fun ω _ => ?_
  by_cases hh : H ω = h <;> simp [w, Prod.mk.injEq, show ω.1.2.2.2 = H ω from rfl, hh]

end Noncomputability.Sampling.Pivot.BellDraw
end

/- Noncomputability.SeedRow -/
section
/-! # Independent rows from the same public randomness -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ}

/-- Restore the survival decision at each port from its membership bit. -/
theorem formRow_bijective (b n : ℕ) : Function.Bijective (formRow (b := b) (n := n)) := by
  let e : Parts b n ≃ Seeds b n × Masks n :=
    { toFun := formRow
      invFun := fun z => ((fun i => (z.1 i).1), (fun i => (z.1 i).2.1),
        fun i => ((z.1 i).2.2.1, decide (i ∈ z.2), (z.1 i).2.2.2))
      left_inv := by
        intro z
        refine Prod.ext rfl (Prod.ext rfl ?_)
        funext i
        simp [formRow, assemble, BellDraw.kept]
      right_inv := by
        intro z
        refine Prod.ext rfl ?_
        ext i
        simp [formRow, BellDraw.kept] }
  exact e.bijective

/-- Packing separates the survival set from the seeds, preserving every
probability including that of unused marks and proposals. -/
theorem parts_law (b : ℕ) (θ a u d : ℝ) (t : Fin n → ℝ) (P : Fin n → Fin n → ℝ) :
    law (partsMass θ a u d t P) (formRow (b := b)) =
      fun z => rowMass θ a u d t P z.1 * maskMass (1-d) z.2 := by
  funext z
  obtain ⟨x, rfl⟩ := (formRow_bijective b n).surjective z
  rw [law, sum_eq_single_of_mem x (mem_univ _)]
  · rw [if_pos rfl]
    simp only [partsMass, decisionArray, decisionMass, rowMass, seedMass, formRow, assemble,
      maskMass, BellDraw.kept, mem_filter, mem_univ, true_and, sub_sub_cancel,
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Nat.cast_pow, inv_pow]
    ac_rfl
  · intro y _ h
    exact if_neg (fun eq => h ((formRow_bijective b n).injective eq))

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ArrayPush -/
section
/-! # Product laws under coordinate maps and changes of indexing -/

namespace Noncomputability.Sampling
open Control Finset

/-- Each coordinate may have its own weights and observation function. -/
theorem array_push {n : ℕ} {X Y : Type} [Fintype X] [DecidableEq Y]
    (p : Fin n → X → ℝ) (f : Fin n → X → Y) :
    law (fun x : Fin n → X => ∏ i, p i (x i)) (fun x i => f i (x i)) =
      fun y => ∏ i, law (p i) (f i) (y i) := by
  funext y
  unfold law
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (fun i => f i (x i)) = y
  · rw [if_pos h]
    exact prod_congr rfl fun i _ => (if_pos (congrFun h i)).symm
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem pair_push {X Y U V : Type} [Fintype X] [Fintype Y] [DecidableEq U] [DecidableEq V]
    (p : X → ℝ) (q : Y → ℝ) (f : X → U) (g : Y → V) :
    law (fun x : X × Y => p x.1 * q x.2) (fun x => (f x.1, g x.2)) =
      fun y => law p f y.1 * law q g y.2 := by
  funext y
  unfold law
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : f x = y.1 <;> by_cases k : g z = y.2 <;>
    simp [Prod.ext_iff, h, k]

private theorem transport {A B : Type} [Fintype A] [DecidableEq B]
    (e : A ≃ B) (p : A → ℝ) (q : B → ℝ) (mass : ∀ x, p x = q (e x)) :
    law p e = q := by
  funext y
  rw [law, sum_eq_single_of_mem (e.symm y) (mem_univ _)]
  · rw [mass, e.apply_symm_apply, if_pos rfl]
  · intro x _ h
    exact if_neg (fun eq => h (e.injective (eq.trans (e.apply_symm_apply _).symm)))

/-- Attach the independent survival bit to the local data at each port. -/
theorem mask_push {n : ℕ} {X : Type} [Fintype X] [DecidableEq X]
    (p : Fin n → X → ℝ) (d : ℝ) :
    law (fun x : (Fin n → X) × Masks n => (∏ i, p i (x.1 i)) * maskMass (1-d) x.2)
      (fun x i => (x.1 i, decide (i ∈ x.2))) =
      fun y => ∏ i, p i (y i).1 * (if (y i).2 then 1-d else d) := by
  let e : ((Fin n → X) × Masks n) ≃ (Fin n → X × Bool) :=
    { toFun := fun x i => (x.1 i, decide (i ∈ x.2))
      invFun := fun y => (fun i => (y i).1, univ.filter fun i => (y i).2)
      left_inv := by
        intro x
        refine Prod.ext rfl ?_
        ext i
        simp
      right_inv := by
        intro y
        funext i
        simp }
  apply transport e
  intro x
  rw [prod_mul_distrib]
  simp [e, maskMass]

/-- Separating the two fields of a paired array preserves the two product laws. -/
theorem unzip_push {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (p : Fin n → X → ℝ) (q : Fin n → Y → ℝ) :
    law (fun x : Fin n → X × Y => ∏ i, p i (x i).1 * q i (x i).2)
      (fun x => ((fun i => (x i).1), (fun i => (x i).2))) =
      fun y => (∏ i, p i (y.1 i)) * ∏ i, q i (y.2 i) := by
  let e : (Fin n → X × Y) ≃ (Fin n → X) × (Fin n → Y) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  apply transport e
  intro x
  exact prod_mul_distrib

end Noncomputability.Sampling
end

/- Noncomputability.EncodeRecord -/
section
/-! # The diagonal blocks after relabelling a record -/

namespace Noncomputability.Sampling
open Finset ReferencePurity
open scoped Matrix Kronecker

variable {A B K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype K] [DecidableEq K]

theorem encode_blocks (f : A → K) (ρ : QIT.State (A × B)) (i j : K) :
    ReferencePurity.block (encodeRecord f ρ).matrix i j =
      if i = j then ∑ a, if f a = i then ReferencePurity.block ρ.matrix a a else 0 else 0 := by
  rw [encodeRecord, prepare_blocks]
  ext x y : 1
  by_cases h : i = j
  · subst j
    simp only [if_true, block, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      QIT.Classical.basisState_matrix, Matrix.single_apply, and_self]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : f a = i <;> simp [ha, block]
  · simp only [if_neg h, block, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      QIT.Classical.basisState_matrix, Matrix.single_apply, Matrix.zero_apply]
    refine sum_eq_zero fun a _ => ?_
    have ne : ¬(f a = i ∧ f a = j) := fun e => h (e.1.symm.trans e.2)
    rw [if_neg ne, zero_mul]

end Noncomputability.Sampling
end

/- Noncomputability.EncodeEntropy -/
section
/-! # Injective relabelling preserves the entropy of a classical record -/

namespace Noncomputability.Sampling
open Finset ReferencePurity
open scoped Matrix Kronecker ComplexOrder

variable {A B K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype K] [DecidableEq K]

private theorem embedding_entropy {X Y : Type} [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] (ρ : QIT.State X) (σ : QIT.State Y)
    (M : Matrix Y X ℂ) (iso : Mᴴ * M = 1) (eq : σ.matrix = M * ρ.matrix * Mᴴ) :
    σ.vonNeumann = ρ.vonNeumann := by
  have poly := QIT.Matrix.charpoly_isometry_conj M ρ.matrix iso
  rw [← eq] at poly
  have roots := QIT.Matrix.roots_re_xlog2_sum_eq_of_X_pow_mul_eq
    (Matrix.charpoly_monic σ.matrix).ne_zero (Matrix.charpoly_monic ρ.matrix).ne_zero poly
  rw [σ.pos.isHermitian.roots_charpoly_eq_eigenvalues,
    ρ.pos.isHermitian.roots_charpoly_eq_eigenvalues] at roots
  rw [QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset,
    QIT.State.vonNeumann_eq_neg_sum_eigenvalueMultiset]
  congr 1
  simpa [QIT.eigenvalueMultiset, Multiset.map_map, Function.comp_def] using roots

theorem encode_entropy (f : A → K) (ρ : QIT.State (A × B)) (inj : Function.Injective f)
    (diag : ∀ i j, i ≠ j → ReferencePurity.block ρ.matrix i j = 0) :
    (encodeRecord f ρ).vonNeumann = ρ.vonNeumann := by
  let E : Matrix K A ℂ := fun k a => if f a = k then 1 else 0
  have iso : Eᴴ * E = 1 := by
    ext i j : 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp only [E, apply_ite star, star_one,
      star_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, Matrix.one_apply]
    simp [inj.eq_iff, eq_comm]
  have write (a) : E * (QIT.Classical.basisState a).matrix * Eᴴ =
      (QIT.Classical.basisState (f a)).matrix := by
    ext i j : 1
    rw [QIT.Classical.basisState_matrix, QIT.Classical.basisState_matrix, Matrix.mul_apply,
      sum_eq_single_of_mem a (mem_univ _)]
    · rw [Matrix.mul_single_apply_same, Matrix.conjTranspose_apply, Matrix.single_apply]
      by_cases h : f a = i <;> by_cases k : f a = j <;> simp [E, h, k]
    · intro u _ hu
      rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hu, zero_mul]
  have original : (encodeRecord id ρ).matrix = ρ.matrix := by
    ext ⟨i,u⟩ ⟨j,v⟩ : 1
    have same : block (encodeRecord id ρ).matrix i j = block ρ.matrix i j := by
      rw [encode_blocks]
      by_cases h : i = j
      · subst j
        rw [if_pos rfl, sum_eq_single_of_mem i (mem_univ _)]
        · exact if_pos rfl
        · exact fun a _ ha => if_neg ha
      · rw [if_neg h, diag i j h]
    exact congrArg (fun M : QIT.CMatrix B => M u v) same
  refine embedding_entropy ρ _ (E ⊗ₖ (1 : QIT.CMatrix B)) ?_ ?_
  · rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      iso, Matrix.one_mul, Matrix.one_kronecker_one]
  · rw [← original, encodeRecord, encodeRecord, prepare_blocks, prepare_blocks,
      Matrix.mul_sum, Matrix.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, write]
    rfl

end Noncomputability.Sampling
end

/- Noncomputability.ObservationLaw -/
section
/-! # Marginals and relabelling of a local observation -/

namespace Noncomputability.Sampling
open Control ReferencePurity Finset
open scoped Matrix
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {A B K Z : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype K] [DecidableEq K] [Fintype Z] [DecidableEq Z]

/-- A channel applied to the second register preserves the distribution
of the first, including when the input is entangled. -/
theorem observation_fst (Γ : QIT.Channel B Z) (ρ : QIT.State (A × B)) (a : A) :
    (ρ.marginalA.matrix a a).re = ∑ z, observationLaw Γ ρ (a,z) := by
  rw [← QIT.State.marginalA_applyState_id_prod ρ Γ]
  unfold observationLaw
  rw [← Complex.re_sum]
  rfl

private theorem observation_entry (Γ : QIT.Channel B Z) (ρ : QIT.State (A × B)) (a : A) (z : Z) :
    observationLaw Γ ρ (a,z) = (Γ.map (block ρ.matrix a a) z z).re :=
  congrArg Complex.re (QIT.MatrixMap.kron_idChannel_left_apply_slice Γ.map ρ.matrix (a,z) (a,z))

/-- Relabelling the first record groups the joint probabilities by
fibers of that map. The channel on the second factor is arbitrary. -/
theorem observation_push (f : A → K) (Γ : QIT.Channel B Z) (ρ : QIT.State (A × B)) :
    observationLaw Γ (encodeRecord f ρ) =
      Control.law (observationLaw Γ ρ) (fun i => (f i.1,i.2)) := by
  funext ⟨k,z⟩
  rw [observation_entry, encode_blocks, if_pos rfl, map_sum, Matrix.sum_apply,
    Complex.re_sum, Control.law, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem z (mem_univ z)]
  · by_cases h : f a = k <;> simp [h, observation_entry]
  · intro y _ ne
    exact if_neg fun h => ne (congrArg Prod.snd h)

end Noncomputability.Sampling
end

/- Noncomputability.ObservationRead -/
section
/-! # Processing a side register and retaining the observed symbol -/

namespace Noncomputability.Sampling
open Control ReferencePurity Finset
open scoped Matrix ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

/-- The initial record is classical. The side register can be correlated
with it arbitrarily. Reading the processed register and coarsening its
symbol therefore gives the joint distribution pushed forward by u. -/
theorem observation_read {A B Z O : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype Z] [DecidableEq Z] [Fintype O] [DecidableEq O]
    (Γ : QIT.Channel B Z) (ρ : QIT.State (A × B)) (u : Z → O)
    (off : ∀ a a', a ≠ a' → ReferencePurity.block ρ.matrix a a' = 0) :
    (((QIT.Channel.idChannel A).prod
      ((QIT.Channel.prepare (fun z => QIT.Classical.basisState (u z))).comp Γ)).applyState ρ).matrix =
      Matrix.diagonal (fun i =>
        (Control.law (observationLaw Γ ρ) (fun j => (j.1, u j.2)) i : ℂ)) := by
  let σ := ((QIT.Channel.idChannel A).prod Γ).applyState ρ
  let Λ := QIT.Channel.prepare fun z => QIT.Classical.basisState (u z)
  have diag (a : A) (z : Z) :
      Γ.map (ReferencePurity.block ρ.matrix a a) z z = (observationLaw Γ ρ (a,z) : ℂ) := by
    have entry : σ.matrix (a,z) (a,z) = Γ.map (ReferencePurity.block ρ.matrix a a) z z :=
      QIT.MatrixMap.kron_idChannel_left_apply_slice Γ.map ρ.matrix (a,z) (a,z)
    exact entry.symm.trans (Complex.ext rfl
      (Complex.nonneg_iff.mp (σ.pos.diag_nonneg (i := (a,z)))).2.symm)
  have fiber (a : A) (o : O) :
      Control.law (observationLaw Γ ρ) (fun j => (j.1,u j.2)) (a,o) =
        ∑ z, if u z = o then observationLaw Γ ρ (a,z) else 0 := by
    rw [Control.law, Fintype.sum_prod_type, sum_eq_single_of_mem a (mem_univ a)]
    · simp
    · intro a' _ ne
      simp [ne]
  ext ⟨a,o⟩ ⟨a',o'⟩ : 1
  change QIT.MatrixMap.kron (QIT.Channel.idChannel A).map (Λ.comp Γ).map
    ρ.matrix (a,o) (a',o') = _
  rw [QIT.MatrixMap.kron_idChannel_left_apply_slice]
  change Λ.map (Γ.map (ReferencePurity.block ρ.matrix a a')) o o' = _
  by_cases ha : a = a'
  · subst a'
    unfold Λ
    rw [QIT.Channel.prepare_map, Matrix.sum_apply]
    by_cases ho : o = o'
    · subst o'
      rw [Matrix.diagonal_apply_eq, fiber, Complex.ofReal_sum]
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : u z = o <;> simp [hz, diag]
    · rw [Matrix.diagonal_apply_ne _ (fun h => ho (congrArg Prod.snd h))]
      refine sum_eq_zero fun z _ => ?_
      have ne : ¬ (u z = o ∧ u z = o') := fun h => ho (h.1.symm.trans h.2)
      rw [Matrix.smul_apply, QIT.Classical.basisState_matrix, Matrix.single_apply, if_neg ne,
        smul_zero]
  · rw [off _ _ ha, map_zero, map_zero, Matrix.zero_apply,
      Matrix.diagonal_apply_ne _ (fun h => ha (congrArg Prod.fst h))]

end Noncomputability.Sampling
end


