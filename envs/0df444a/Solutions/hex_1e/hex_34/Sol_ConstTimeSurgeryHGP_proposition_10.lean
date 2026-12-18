-- Prove2me | solution 1 for ConstTimeSurgeryHGP.proposition_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:19:58.881231+00:00
-- url     : https://prove2.me/submissions/3702b2cb-61ea-45d9-be9b-b0b35c9b6d28

import Mathlib
import Definitions.hex_7c.hex_36.Def_ConstTimeSurgeryHGP_Toric

open ConstTimeSurgeryHGP
open scoped Kronecker

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace P10

open BasedComplex

/-- Over a field, a vector orthogonal to `ker A` lies in the range of `Aᵀ`. -/
lemma mem_range_transpose {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n (ZMod 2)) (v : n → ZMod 2) (hv : ∀ w, A.mulVec w = 0 → v ⬝ᵥ w = 0) :
    ∃ u : m → ZMod 2, v = A.transpose.mulVec u := by
  have hmem : dotProductEquiv (ZMod 2) n v ∈
      (LinearMap.ker (Matrix.mulVecLin A)).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
    simp [hv w hw]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hmem
  obtain ⟨ψ, hψ⟩ := hmem
  refine ⟨(dotProductEquiv (ZMod 2) m).symm ψ, ?_⟩
  set u := (dotProductEquiv (ZMod 2) m).symm ψ with hu
  have hψu : ψ = dotProductEquiv (ZMod 2) m u := by rw [hu, LinearEquiv.apply_symm_apply]
  have key : ∀ w, u ⬝ᵥ A.mulVec w = v ⬝ᵥ w := by
    intro w
    have := congrArg (fun φ : Module.Dual (ZMod 2) (n → ZMod 2) => φ w) hψ
    simp only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, hψu] at this
    simpa using this
  funext j
  have := key (Pi.single j 1)
  rw [Matrix.dotProduct_mulVec, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  rw [Matrix.mulVec_transpose]
  exact this.symm

lemma kron_bd_apply {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (u u' : α) (v v' : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B) (u, v) (u', v') =
      A u u' * (if v = v' then 1 else 0) + (if u = u' then 1 else 0) * B v v' := by
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma kron_bdT_mulVec {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (x : α × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B).transpose.mulVec x (u, v) =
      A.transpose.mulVec (fun u' => x (u', v)) u + B.transpose.mulVec (fun v' => x (u, v')) v := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  rw [Fintype.sum_prod_type]
  simp only [kron_bd_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'
      simp [hu']
    · simp

lemma kron_bd_mulVec {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix α α (ZMod 2)) (B : Matrix β β (ZMod 2)) (x : α × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2)) + (1 : Matrix α α (ZMod 2)) ⊗ₖ B).mulVec x (u, v) =
      A.mulVec (fun u' => x (u', v)) u + B.mulVec (fun v' => x (u, v')) v := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [kron_bd_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun u' _ => ?_
    simp [ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · rw [Finset.sum_eq_single u]
    · simp
    · intro u' _ hu'
      simp [Ne.symm hu']
    · simp

/-- The coboundary of the tensor product acts factorwise. -/
lemma sum_tensor' {G D : BasedComplex} {M : Type} [AddCommMonoid M] (f : (tensor G D).Cell → M) :
    ∑ p, f p = ∑ u : G.Cell, ∑ v : D.Cell, f (u, v) :=
  Fintype.sum_prod_type f

lemma tensor_bdT_mulVec {G D : BasedComplex} (x : (tensor G D).Cell → ZMod 2) (u : G.Cell)
    (v : D.Cell) :
    (tensor G D).bd.transpose.mulVec x (u, v) =
      G.bd.transpose.mulVec (fun u' => x (u', v)) u +
        D.bd.transpose.mulVec (fun v' => x (u, v')) v :=
  kron_bdT_mulVec G.bd D.bd x u v

/-- The boundary of the tensor product acts factorwise. -/
lemma tensor_bd_mulVec {G D : BasedComplex} (x : (tensor G D).Cell → ZMod 2) (u : G.Cell)
    (v : D.Cell) :
    (tensor G D).bd.mulVec x (u, v) =
      G.bd.mulVec (fun u' => x (u', v)) u + D.bd.mulVec (fun v' => x (u, v')) v :=
  kron_bd_mulVec G.bd D.bd x u v

lemma wt_eq_sum {X : Type} [Fintype X] (x : X → ZMod 2) :
    wt x = ∑ a, if x a ≠ 0 then 1 else 0 := by
  unfold wt; rw [Finset.card_filter]

lemma zmod2_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert x hx; decide

lemma two_add_self {X : Type} (u : X → ZMod 2) : u + u = 0 := by
  funext p; exact CharTwo.add_self_eq_zero (u p)

/-- A chain orthogonal to all cycles of its degree is a coboundary of a chain one degree lower. -/
lemma exists_coboundary (G : BasedComplex) (k : ℤ) (z : G.Cell → ZMod 2) (hz : G.IsChain k z)
    (horth : ∀ w, G.IsChain k w → G.bd.mulVec w = 0 → z ⬝ᵥ w = 0) :
    ∃ α, G.IsChain (k - 1) α ∧ z = G.bd.transpose.mulVec α := by
  classical
  obtain ⟨u, hu⟩ := mem_range_transpose G.bd z (by
    intro w hw
    let wk : G.Cell → ZMod 2 := fun e => if G.deg e = k then w e else 0
    have hwk : G.IsChain k wk := by
      intro e he
      by_contra h
      exact he (if_neg h)
    have hbwk : G.bd.mulVec wk = 0 := by
      funext e'
      have h0 := congrFun hw e'
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
      by_cases he' : G.deg e' + 1 = k
      · rw [← h0]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [wk, if_pos (by omega : G.deg e = k)]
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [wk, if_neg (by omega : ¬ G.deg e = k), mul_zero]
    have hzw : z ⬝ᵥ w = z ⬝ᵥ wk := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : G.deg e = k
      · simp [wk, he]
      · have : z e = 0 := by by_contra h; exact he (hz e h)
        simp [this]
    rw [hzw]
    exact horth wk hwk hbwk)
  let α : G.Cell → ZMod 2 := fun e => if G.deg e = k - 1 then u e else 0
  refine ⟨α, ?_, ?_⟩
  · intro e he
    by_contra h
    exact he (if_neg h)
  · funext e
    rw [hu]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    by_cases he : G.deg e = k
    · refine Finset.sum_congr rfl fun e' _ => ?_
      by_cases hbe : G.bd e' e = 0
      · simp [hbe]
      · have := G.bd_deg e' e hbe
        simp only [α, if_pos (by omega : G.deg e' = k - 1)]
    · have h1 : (∑ e', G.bd e' e * α e') = 0 := by
        refine Finset.sum_eq_zero fun e' _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [α, if_neg (by omega : ¬ G.deg e' = k - 1), mul_zero]
      rw [h1]
      have hze : z e = 0 := by by_contra h; exact he (hz e h)
      rw [← hze, hu]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

lemma zmod2_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

lemma chain_add {X : BasedComplex} {k : ℤ} {u v : X.Cell → ZMod 2} (hu : X.IsChain k u)
    (hv : X.IsChain k v) : X.IsChain k (u + v) := by
  intro p hp
  by_cases h : u p = 0
  · have : v p ≠ 0 := by simpa [h] using hp
    exact hv p this
  · exact hu p h

lemma coboundary_chain (X : BasedComplex) (k : ℤ) (y : X.Cell → ZMod 2) (hy : X.IsChain k y) :
    X.IsChain (k + 1) (X.bd.transpose.mulVec y) := by
  intro e he
  obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 : X.bd e' e ≠ 0 := left_ne_zero_of_mul he'
  have h2 : y e' ≠ 0 := right_ne_zero_of_mul he'
  have := X.bd_deg e' e h1
  rw [hy e' h2] at this
  omega

lemma bdT_bdT (X : BasedComplex) (y : X.Cell → ZMod 2) :
    X.bd.transpose.mulVec (X.bd.transpose.mulVec y) = 0 := by
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, X.bd_sq, Matrix.transpose_zero,
    Matrix.zero_mulVec]

lemma cone_bd_mulVec {A C : BasedComplex} (f : ChainMap A C) (b : A.Cell → ZMod 2)
    (y : C.Cell → ZMod 2) :
    (cone f).bd.mulVec (Sum.elim b y : (cone f).Cell → ZMod 2) =
      (Sum.elim (A.bd.mulVec b) (f.mat.mulVec b + C.bd.mulVec y) : (cone f).Cell → ZMod 2) := by
  show (Matrix.fromBlocks A.bd 0 f.mat C.bd).mulVec (Sum.elim b y) = _
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    add_zero]

lemma elim_split {A C : BasedComplex} (f : ChainMap A C) (z : (cone f).Cell → ZMod 2) :
    z = (Sum.elim (fun a => z (Sum.inl a)) (fun q => z (Sum.inr q)) : (cone f).Cell → ZMod 2) := by
  funext p; cases p <;> rfl

lemma chain_map {A C : BasedComplex} (f : ChainMap A C) {k : ℤ} {b : A.Cell → ZMod 2}
    (hb : A.IsChain k b) : C.IsChain k (f.mat.mulVec b) := by
  intro q hq
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have h1 : f.mat q a ≠ 0 := left_ne_zero_of_mul ha
  have h2 : b a ≠ 0 := right_ne_zero_of_mul ha
  rw [f.mat_deg q a h1]
  exact hb a h2

lemma comm_mulVec {A C : BasedComplex} (f : ChainMap A C) (b : A.Cell → ZMod 2) :
    C.bd.mulVec (f.mat.mulVec b) = f.mat.mulVec (A.bd.mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.comm]

lemma boundary_chain (X : BasedComplex) (k : ℤ) (y : X.Cell → ZMod 2) (hy : X.IsChain (k + 1) y) :
    X.IsChain k (X.bd.mulVec y) := by
  intro e he
  obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 : X.bd e e' ≠ 0 := left_ne_zero_of_mul he'
  have h2 : y e' ≠ 0 := right_ne_zero_of_mul he'
  have := X.bd_deg e e' h1
  rw [hy e' h2] at this
  omega

lemma bd_bd (X : BasedComplex) (y : X.Cell → ZMod 2) : X.bd.mulVec (X.bd.mulVec y) = 0 := by
  rw [Matrix.mulVec_mulVec, X.bd_sq, Matrix.zero_mulVec]

lemma kron_one_mulVec {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Matrix γ α (ZMod 2)) (x : α × β → ZMod 2) (q : γ) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2))).mulVec x (q, v) = A.mulVec (fun u => x (u, v)) q := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma tensorId_mulVec {A C D : BasedComplex} (f : ChainMap A C) (x : (tensor A D).Cell → ZMod 2)
    (q : C.Cell) (v : D.Cell) :
    (f.tensorId D).mat.mulVec x (q, v) = f.mat.mulVec (fun u => x (u, v)) q :=
  kron_one_mulVec f.mat x q v

/-- `H_0(G ⊗ D) = 0` when `H_0(G) = H_{-1}(G) = 0`, `G` three-term and `D` two-term. -/
lemma tensor_H0 {G D : BasedComplex} (hG3 : IsThreeTerm G) (hD : IsTwoTerm D)
    (hH0 : G.HomologyVanishes 0) (hHm1 : G.HomologyVanishes (-1)) :
    (tensor G D).HomologyVanishes 0 := by
  classical
  have hGdeg : ∀ u, G.deg u = 1 ∨ G.deg u = 0 ∨ G.deg u = -1 := by
    intro u; have := hG3 u
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hDdeg : ∀ v, D.deg v = 1 ∨ D.deg v = 0 := by
    intro v; have := hD v
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hDbd1 : ∀ v v', D.deg v = 1 → D.bd v v' = 0 := by
    intro v v' hv; by_contra h; have := D.bd_deg v v' h; rcases hDdeg v' with h' | h' <;> omega
  have hDbd0 : ∀ v v', D.deg v' = 0 → D.bd v v' = 0 := by
    intro v v' hv'; by_contra h; have := D.bd_deg v v' h; rcases hDdeg v with h' | h' <;> omega
  intro a ⟨hach, hacyc⟩
  have hadeg : ∀ u v, a (u, v) ≠ 0 → G.deg u + D.deg v = 0 := fun u v h => hach (u, v) h
  have hcyc : ∀ u v, G.bd.mulVec (fun u' => a (u', v)) u + D.bd.mulVec (fun v' => a (u, v')) v
      = 0 := by
    intro u v
    have h1 := tensor_bd_mulVec a u v
    have h2 : (tensor G D).bd.mulVec a (u, v) = 0 := congrFun hacyc (u, v)
    rw [h1] at h2
    exact h2
  -- columns over `D_1` are `(-1)`-cycles of `G`
  have hA : ∀ v, ∃ β, G.IsChain (-1 + 1) β ∧
      (fun u => if D.deg v = 1 then a (u, v) else 0) = G.bd.mulVec β := by
    intro v
    refine hHm1 _ ⟨?_, ?_⟩
    · intro u hu
      by_cases hv : D.deg v = 1
      · simp only [if_pos hv] at hu; have := hadeg u v hu; omega
      · simp only [if_neg hv] at hu; exact absurd rfl hu
    · funext e
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hbe : G.bd e u = 0
      · rw [hbe, zero_mul]
      · by_cases hv : D.deg v = 1
        · simp only [if_pos hv]
          by_cases hau : a (u, v) = 0
          · rw [hau, mul_zero]
          · have h1 := hadeg u v hau
            have h2 := G.bd_deg e u hbe
            rcases hGdeg e with h3 | h3 | h3 <;> omega
        · simp only [if_neg hv, mul_zero]
  choose β hβ hβa using hA
  let b1 : (tensor G D).Cell → ZMod 2 := fun p => if D.deg p.2 = 1 then β p.2 p.1 else 0
  have hb1ch : (tensor G D).IsChain 1 b1 := by
    rintro ⟨u, v⟩ hp
    by_cases hv : D.deg v = 1
    · have h1 : β v u ≠ 0 := by simpa [b1, hv] using hp
      have := hβ v u h1
      show G.deg u + D.deg v = 1
      omega
    · exact absurd (by simp [b1, hv]) hp
  set a' : (tensor G D).Cell → ZMod 2 := a + (tensor G D).bd.mulVec b1 with ha'
  have ha'ch : (tensor G D).IsChain 0 a' :=
    chain_add hach (boundary_chain _ 0 b1 (by simpa using hb1ch))
  have ha'cyc : (tensor G D).bd.mulVec a' = 0 := by
    rw [ha', Matrix.mulVec_add, hacyc, bd_bd, add_zero]
  have ha'1 : ∀ u v, D.deg v = 1 → a' (u, v) = 0 := by
    intro u v hv
    have h1 := tensor_bd_mulVec b1 u v
    have hG : G.bd.mulVec (fun u' => b1 (u', v)) u = a (u, v) := by
      have e1 : (fun u' => b1 (u', v)) = β v := by funext u'; simp [b1, hv]
      rw [e1, ← hβa v]
      simp [hv]
    have hDp : D.bd.mulVec (fun v' => b1 (u, v')) v = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun v' _ => by rw [hDbd1 v v' hv, zero_mul]
    show a (u, v) + (tensor G D).bd.mulVec b1 (u, v) = 0
    rw [h1, hG, hDp, add_zero]
    exact CharTwo.add_self_eq_zero _
  -- columns over `D_0` are `0`-cycles of `G`
  have hB : ∀ v, ∃ α, G.IsChain (0 + 1) α ∧
      (fun u => if D.deg v = 0 then a' (u, v) else 0) = G.bd.mulVec α := by
    intro v
    refine hH0 _ ⟨?_, ?_⟩
    · intro u hu
      by_cases hv : D.deg v = 0
      · simp only [if_pos hv] at hu; have := ha'ch (u, v) hu
        change G.deg u + D.deg v = 0 at this
        omega
      · simp only [if_neg hv] at hu; exact absurd rfl hu
    · by_cases hv : D.deg v = 0
      · funext u
        have h1 := tensor_bd_mulVec a' u v
        have h2 : (tensor G D).bd.mulVec a' (u, v) = 0 := congrFun ha'cyc (u, v)
        rw [h1] at h2
        have hDp : D.bd.mulVec (fun v' => a' (u, v')) v = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_eq_zero fun v' _ => ?_
          by_cases hbv : D.bd v v' = 0
          · rw [hbv, zero_mul]
          · have := D.bd_deg v v' hbv
            rw [ha'1 u v' (by omega), mul_zero]
        rw [hDp, add_zero] at h2
        simpa [hv] using h2
      · funext u; simp [Matrix.mulVec, dotProduct, if_neg hv]
  choose α hα hαa using hB
  let b2 : (tensor G D).Cell → ZMod 2 := fun p => if D.deg p.2 = 0 then α p.2 p.1 else 0
  have hb2ch : (tensor G D).IsChain 1 b2 := by
    rintro ⟨u, v⟩ hp
    by_cases hv : D.deg v = 0
    · have h1 : α v u ≠ 0 := by simpa [b2, hv] using hp
      have := hα v u h1
      show G.deg u + D.deg v = 1
      omega
    · exact absurd (by simp [b2, hv]) hp
  have hb2 : (tensor G D).bd.mulVec b2 = a' := by
    funext p
    obtain ⟨u, v⟩ := p
    have h1 := tensor_bd_mulVec b2 u v
    rw [h1]
    by_cases hv : D.deg v = 0
    · have e1 : (fun u' => b2 (u', v)) = α v := by funext u'; simp [b2, hv]
      have hDp : D.bd.mulVec (fun v' => b2 (u, v')) v = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun v' _ => ?_
        by_cases hbv : D.bd v v' = 0
        · rw [hbv, zero_mul]
        · have := D.bd_deg v v' hbv
          have hv' : ¬ D.deg v' = 0 := by omega
          simp [b2, hv']
      rw [e1, ← hαa v, hDp, add_zero]
      simp [hv]
    · have hv1 : D.deg v = 1 := by rcases hDdeg v with h | h; exact h; exact absurd h hv
      have e1 : (fun u' => b2 (u', v)) = 0 := by funext u'; simp [b2, hv]
      have hDp : D.bd.mulVec (fun v' => b2 (u, v')) v = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_eq_zero fun v' _ => by rw [hDbd1 v v' hv1, zero_mul]
      rw [e1, Matrix.mulVec_zero, hDp, add_zero, ha'1 u v hv1]
      rfl
  refine ⟨b2 + b1, by simpa using chain_add hb2ch hb1ch, ?_⟩
  rw [Matrix.mulVec_add, hb2, ha', add_assoc, two_add_self, add_zero]


lemma zmod2_add_eq_zero' (a : ZMod 2) (h : a + 1 = 0) : a = 1 := by
  revert a h; decide


section S2
variable {A C : BasedComplex}

lemma chain_eq_zero {X : BasedComplex} {k : ℤ} (hk : ∀ p, X.deg p ≠ k) (u : X.Cell → ZMod 2)
    (hu : X.IsChain k u) : u = 0 := by
  funext p
  by_contra h
  exact hk p (hu p h)

/-- The boundary of the direct sum acts blockwise. -/
lemma sigma_bd_mulVec {t : ℕ} (G : Fin t → BasedComplex) (v : (sigmaComplex G).Cell → ZMod 2)
    (i : Fin t) (a : (G i).Cell) :
    (sigmaComplex G).bd.mulVec v ⟨i, a⟩ = (G i).bd.mulVec (fun b => v ⟨i, b⟩) a := by
  show (Matrix.blockDiagonal' fun j => (G j).bd).mulVec v ⟨i, a⟩ = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The summed chain map is the sum of the component maps. -/
lemma sumMap_mulVec {t : ℕ} {G : Fin t → BasedComplex} (g : ∀ i, ChainMap (G i) C)
    (v : (sigmaComplex G).Cell → ZMod 2) :
    (sumMap g).mat.mulVec v = ∑ i, (g i).mat.mulVec (fun b => v ⟨i, b⟩) := by
  funext q
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
  show ∑ x : (Σ i, (G i).Cell), (g x.1).mat q x.2 * v x = _
  rw [Fintype.sum_sigma]

/-- Homology of a direct sum vanishes when it vanishes for every summand. -/
lemma sigma_homologyVanishes {t : ℕ} (G : Fin t → BasedComplex) (k : ℤ)
    (h : ∀ i, (G i).HomologyVanishes k) : (sigmaComplex G).HomologyVanishes k := by
  intro u hu
  have hcyc : ∀ i, (G i).IsCycle k (fun a => u ⟨i, a⟩) := by
    intro i
    refine ⟨fun a ha => hu.1 ⟨i, a⟩ ha, ?_⟩
    funext a
    rw [← sigma_bd_mulVec]
    exact congrFun hu.2 ⟨i, a⟩
  choose v hv hvu using fun i => h i _ (hcyc i)
  refine ⟨fun p => v p.1 p.2, fun p hp => hv p.1 p.2 hp, ?_⟩
  funext ⟨i, a⟩
  rw [sigma_bd_mulVec]
  exact congrFun (hvu i) a

end S2

lemma cone_bdT_mulVec {A C : BasedComplex} (f : ChainMap A C) (α : A.Cell → ZMod 2)
    (β : C.Cell → ZMod 2) :
    (cone f).bd.transpose.mulVec (Sum.elim α β : (cone f).Cell → ZMod 2) =
      (Sum.elim (A.bd.transpose.mulVec α + f.mat.transpose.mulVec β) (C.bd.transpose.mulVec β) :
        (cone f).Cell → ZMod 2) := by
  show (Matrix.fromBlocks A.bd 0 f.mat C.bd).transpose.mulVec (Sum.elim α β) = _
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Matrix.transpose_zero, Matrix.zero_mulVec, zero_add]

lemma kron_one_transpose_mulVec {α β γ : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype γ] (A : Matrix γ α (ZMod 2)) (x : γ × β → ZMod 2) (u : α) (v : β) :
    (A ⊗ₖ (1 : Matrix β β (ZMod 2))).transpose.mulVec x (u, v) =
      A.transpose.mulVec (fun q => x (q, v)) u := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma tensorId_matT_mulVec {A C D : BasedComplex} (f : ChainMap A C)
    (x : (tensor C D).Cell → ZMod 2) (u : A.Cell) (v : D.Cell) :
    (f.tensorId D).mat.transpose.mulVec x (u, v) = f.mat.transpose.mulVec (fun q => x (q, v)) u :=
  kron_one_transpose_mulVec f.mat x u v

/-- The column sums of the cyclic repetition check matrix vanish. -/
lemma cycMat_col_sum {d : ℕ} (j : Fin d) : ∑ k, cycMat d k j = 0 := by
  simp only [cycMat, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact CharTwo.add_self_eq_zero 1

/-- The row sums of the cyclic repetition check matrix vanish. -/
lemma cycMat_row_sum {d : ℕ} (k : Fin d) : ∑ j, cycMat d k j = 0 := by
  simp only [cycMat, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have : (∑ j : Fin d, if k = finRotate d j then (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single ((finRotate d).symm k)]
    · rw [Equiv.apply_symm_apply, if_pos rfl]
    · intro j _ hj
      rw [if_neg]
      intro hk
      apply hj
      rw [hk, Equiv.symm_apply_apply]
    · simp
  rw [this]
  exact CharTwo.add_self_eq_zero 1

lemma toric_bd_apply {M d : ℕ} (p q : (toricCopies M d).Cell) :
    (toricCopies M d).bd p q =
      Matrix.fromBlocks 0 0 ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d) 0 p q := rfl

lemma cyc_bd_apply {d : ℕ} (p q : (cycComplex d).Cell) :
    (cycComplex d).bd p q = Matrix.fromBlocks 0 0 (cycMat d) 0 p q := rfl

lemma mulVec_mul_const {α β : Type} [Fintype β] (A : Matrix α β (ZMod 2)) (x : β → ZMod 2)
    (c : ZMod 2) : A.mulVec (fun i => x i * c) = fun k => A.mulVec x k * c := by
  funext k; simp [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

lemma mulVec_const_mul {α β : Type} [Fintype β] (A : Matrix α β (ZMod 2)) (x : β → ZMod 2)
    (c : ZMod 2) : A.mulVec (fun i => c * x i) = fun k => c * A.mulVec x k := by
  funext k; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma sum_cone' {A C : BasedComplex} (f : ChainMap A C) {N : Type} [AddCommMonoid N]
    (F : (cone f).Cell → N) :
    ∑ p, F p = ∑ x : A.Cell, F (Sum.inl x) + ∑ x : C.Cell, F (Sum.inr x) :=
  Fintype.sum_sum_type F

lemma sum_toric' {M d : ℕ} {N : Type} [AddCommMonoid N] (F : (toricCopies M d).Cell → N) :
    ∑ p, F p = ∑ x : Fin M × Fin d, F (Sum.inl x) + ∑ x : Fin M × Fin d, F (Sum.inr x) :=
  Fintype.sum_sum_type F

lemma sum_cyc' {d : ℕ} {N : Type} [AddCommMonoid N] (F : (cycComplex d).Cell → N) :
    ∑ p, F p = ∑ x : Fin d, F (Sum.inl x) + ∑ x : Fin d, F (Sum.inr x) :=
  Fintype.sum_sum_type F

/-- The all-ones check vector of copy `m` is a cocycle of `C′•` (standard form). -/
lemma toric_onesT {M d : ℕ} (m : Fin M) :
    (Matrix.fromBlocks (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d)
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))).transpose.mulVec
      (Sum.elim 0 (fun p : Fin M × Fin d => if p.1 = m then 1 else 0)) = 0 := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hH : ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d).transpose.mulVec
      (fun p : Fin M × Fin d => if p.1 = m then 1 else 0) = 0 := by
    funext q
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Pi.zero_apply]
    rw [Fintype.sum_prod_type]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single q.1]
    · by_cases hq : q.1 = m
      · simp only [if_pos rfl, if_pos hq]
        exact cycMat_col_sum q.2
      · simp [hq]
    · intro m' _ hm'
      simp [hm']
    · simp
  rw [hH]
  exact Sum.elim_zero_zero

/-- A bit of the cyclic repetition complex is a cocycle (standard form). -/
lemma cyc_bitT {d : ℕ} (j : Fin d) :
    (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) (ZMod 2)) (0 : Matrix (Fin d) (Fin d) (ZMod 2))
      (cycMat d) (0 : Matrix (Fin d) (Fin d) (ZMod 2))).transpose.mulVec
      (fun v : Fin d ⊕ Fin d => if v = Sum.inl j then 1 else 0) = 0 := by
  have e : (fun v : Fin d ⊕ Fin d => if v = Sum.inl j then (1 : ZMod 2) else 0) =
      Sum.elim (fun i => if i = j then 1 else 0) 0 := by
    funext v; cases v <;> simp
  rw [e, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact Sum.elim_zero_zero

lemma cyc_bitT' {d : ℕ} (j : Fin d) :
    (cycComplex d).bd.transpose.mulVec
      (Sum.elim (fun i => if i = j then 1 else 0) 0 : Fin d ⊕ Fin d → ZMod 2) = 0 := by
  show (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) (ZMod 2))
      (0 : Matrix (Fin d) (Fin d) (ZMod 2)) (cycMat d)
      (0 : Matrix (Fin d) (Fin d) (ZMod 2))).transpose.mulVec
      (Sum.elim (fun i => if i = j then 1 else 0) 0) = 0
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact Sum.elim_zero_zero

/-- Bits of `C′•` have zero coboundary (standard form). -/
lemma toric_bitT {M d : ℕ} (u : Fin M × Fin d → ZMod 2) :
    (Matrix.fromBlocks (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d)
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))).transpose.mulVec
      (Sum.elim u 0) = 0 := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact Sum.elim_zero_zero

/-- The all-checks vector of the cyclic repetition complex is a cocycle (standard form). -/
lemma cyc_checksT {d : ℕ} :
    (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) (ZMod 2)) (0 : Matrix (Fin d) (Fin d) (ZMod 2))
      (cycMat d) (0 : Matrix (Fin d) (Fin d) (ZMod 2))).transpose.mulVec
      (Sum.elim 0 (fun _ => 1)) = 0 := by
  rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]
  simp only [Matrix.transpose_zero, Matrix.zero_mulVec, zero_add, add_zero, Matrix.mulVec_zero,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h : (cycMat d).transpose.mulVec (fun _ => (1 : ZMod 2)) = 0 := by
    funext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply]
    exact cycMat_col_sum j
  rw [h]
  exact Sum.elim_zero_zero

/-- A 1-cycle of `C′•` is a cycle of each copy (standard form). -/
lemma toric_cycle {M d : ℕ} (cp : Fin M × Fin d → ZMod 2)
    (h : (Matrix.fromBlocks (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))
      ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d)
      (0 : Matrix (Fin M × Fin d) (Fin M × Fin d) (ZMod 2))).mulVec (Sum.elim cp 0) = 0)
    (m' : Fin M) (k : Fin d) : ∑ j, cycMat d k j * cp (m', j) = 0 := by
  rw [Matrix.fromBlocks_mulVec] at h
  have h2 := congrFun h (Sum.inr (m', k))
  simp only [Sum.elim_inr, Matrix.zero_mulVec, Matrix.mulVec_zero, add_zero, Pi.zero_apply,
    Sum.elim_comp_inl, Sum.elim_comp_inr] at h2
  rw [← h2]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single m']
  · simp
  · intro m'' _ hm''
    simp [Ne.symm hm'']
  · simp

/-- The kernel of the cyclic repetition check matrix consists of constants. -/
lemma cyc_ker_const {n : ℕ} (y : Fin (n + 1) → ZMod 2)
    (hy : ∀ k, ∑ j, cycMat (n + 1) k j * y j = 0) : ∀ k, y k = y 0 := by
  have hstep : ∀ j, y (finRotate (n + 1) j) = y j := by
    intro j
    have h := hy (finRotate (n + 1) j)
    simp only [cycMat, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    have h2 : (∑ x : Fin (n + 1), if finRotate (n + 1) j = finRotate (n + 1) x then y x else 0) =
        y j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hx
        rw [if_neg]
        intro hx'
        exact hx ((finRotate (n + 1)).injective hx').symm
      · simp
    rw [h2] at h
    exact zmod2_add_eq_zero _ _ h
  intro k
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← Fin.coeSucc_eq_succ, ← finRotate_apply, hstep, ih]



/-- The kernel of the transposed cyclic check matrix consists of constants. -/
lemma cyc_kerT_const {n : ℕ} (w : Fin (n + 1) → ZMod 2)
    (hw : ∀ j, ∑ k, cycMat (n + 1) k j * w k = 0) : ∀ k, w k = w 0 := by
  have hstep : ∀ j, w (finRotate (n + 1) j) = w j := by
    intro j
    have h := hw j
    simp only [cycMat, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact (zmod2_add_eq_zero _ _ h).symm
  intro k
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← Fin.coeSucc_eq_succ, ← finRotate_apply, hstep, ih]

/-- A vector of zero parity is in the image of the cyclic check matrix. -/
lemma cyc_image {n : ℕ} (y : Fin (n + 1) → ZMod 2) (hy : ∑ k, y k = 0) :
    ∃ x : Fin (n + 1) → ZMod 2, ∀ k, ∑ j, cycMat (n + 1) k j * x j = y k := by
  obtain ⟨u, hu⟩ := mem_range_transpose (cycMat (n + 1)).transpose y (by
    intro w hw
    have hc := cyc_kerT_const w (fun j => by
      have := congrFun hw j
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using this)
    simp only [dotProduct]
    rw [show ∑ i, y i * w i = ∑ i, y i * w 0 from Finset.sum_congr rfl fun i _ => by rw [hc i],
      ← Finset.sum_mul, hy, zero_mul])
  refine ⟨u, fun k => ?_⟩
  rw [hu, Matrix.transpose_transpose]
  rfl

lemma fromBlocks_row_inr {α β : Type} [Fintype α] [Fintype β] (H : Matrix β α (ZMod 2))
    (X : α ⊕ β → ZMod 2) (q : β) :
    (Matrix.fromBlocks (0 : Matrix α α (ZMod 2)) 0 H (0 : Matrix β β (ZMod 2))).mulVec X
      (Sum.inr q) = ∑ p, H q p * X (Sum.inl p) := by
  rw [Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inr, Matrix.zero_mulVec, add_zero]
  rfl

lemma fromBlocks_row_inl {α β : Type} [Fintype α] [Fintype β] (H : Matrix β α (ZMod 2))
    (X : α ⊕ β → ZMod 2) (p : α) :
    (Matrix.fromBlocks (0 : Matrix α α (ZMod 2)) 0 H (0 : Matrix β β (ZMod 2))).mulVec X
      (Sum.inl p) = 0 := by
  rw [Matrix.fromBlocks_mulVec]
  simp

lemma toric_bd_row_inr {M d : ℕ} (X : (toricCopies M d).Cell → ZMod 2) (m : Fin M) (k : Fin d) :
    (toricCopies M d).bd.mulVec X (Sum.inr (m, k)) = ∑ k', cycMat d k k' * X (Sum.inl (m, k')) := by
  refine (fromBlocks_row_inr ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d) X (m, k)).trans ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
  · simp
  · intro m' _ hm'; simp [Ne.symm hm']
  · simp

lemma toric_bd_row_inl {M d : ℕ} (X : (toricCopies M d).Cell → ZMod 2) (p : Fin M × Fin d) :
    (toricCopies M d).bd.mulVec X (Sum.inl p) = 0 :=
  fromBlocks_row_inl ((1 : Matrix (Fin M) (Fin M) (ZMod 2)) ⊗ₖ cycMat d) X p

lemma cyc_bd_row_inr {d : ℕ} (Y : (cycComplex d).Cell → ZMod 2) (l : Fin d) :
    (cycComplex d).bd.mulVec Y (Sum.inr l) = ∑ j, cycMat d l j * Y (Sum.inl j) :=
  fromBlocks_row_inr (cycMat d) Y l

lemma cyc_bd_row_inl {d : ℕ} (Y : (cycComplex d).Cell → ZMod 2) (j : Fin d) :
    (cycComplex d).bd.mulVec Y (Sum.inl j) = 0 :=
  fromBlocks_row_inl (cycMat d) Y j

/-- The cycle condition of the toric code `C′ ⊗ D` in coordinates. -/
lemma toric_tensor_cycle {M d : ℕ} (c : (tensor (toricCopies M d) (cycComplex d)).Cell → ZMod 2)
    (hc : (tensor (toricCopies M d) (cycComplex d)).bd.mulVec c = 0) (m : Fin M) (k l : Fin d) :
    ∑ k', cycMat d k k' * c (Sum.inl (m, k'), Sum.inr l) +
      ∑ j, cycMat d l j * c (Sum.inr (m, k), Sum.inl j) = 0 := by
  have h2 := tensor_bd_mulVec (G := toricCopies M d) (D := cycComplex d) c (Sum.inr (m, k))
    (Sum.inr l)
  simp only [toric_bd_row_inr, cyc_bd_row_inr] at h2
  exact h2.symm.trans (congrFun hc _)

/-- The horizontal parities of a toric 1-cycle do not depend on the column. -/
lemma toric_hpar {M n : ℕ} (c : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2)
    (hc : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.mulVec c = 0) (m : Fin M)
    (j : Fin (n + 1)) :
    ∑ k, c (Sum.inr (m, k), Sum.inl j) = ∑ k, c (Sum.inr (m, k), Sum.inl 0) := by
  refine cyc_ker_const (fun j => ∑ k, c (Sum.inr (m, k), Sum.inl j)) (fun l => ?_) j
  have h : ∀ k, ∑ j, cycMat (n + 1) l j * c (Sum.inr (m, k), Sum.inl j) =
      ∑ k', cycMat (n + 1) k k' * c (Sum.inl (m, k'), Sum.inr l) := fun k =>
    (zmod2_add_eq_zero _ _ (by rw [add_comm]; exact toric_tensor_cycle c hc m k l))
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, cycMat_col_sum, zero_mul, Finset.sum_const_zero]

/-- The vertical parities of a toric 1-cycle do not depend on the row. -/
lemma toric_vpar {M n : ℕ} (c : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2)
    (hc : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.mulVec c = 0) (m : Fin M)
    (k : Fin (n + 1)) :
    ∑ l, c (Sum.inl (m, k), Sum.inr l) = ∑ l, c (Sum.inl (m, 0), Sum.inr l) := by
  refine cyc_ker_const (fun k => ∑ l, c (Sum.inl (m, k), Sum.inr l)) (fun k => ?_) k
  have h : ∀ l, ∑ k', cycMat (n + 1) k k' * c (Sum.inl (m, k'), Sum.inr l) =
      ∑ j, cycMat (n + 1) l j * c (Sum.inr (m, k), Sum.inl j) := fun l =>
    zmod2_add_eq_zero _ _ (toric_tensor_cycle c hc m k l)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [h]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, cycMat_col_sum, zero_mul, Finset.sum_const_zero]


lemma zmod2_cancel : ∀ a b : ZMod 2, b = a + (b + a) := by decide

/-- A toric 1-cycle with vanishing horizontal and vertical parities is a boundary. -/
lemma toric_complete {M n : ℕ}
    (c : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2)
    (hc : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).IsCycle 1 c)
    (hH : ∀ m, ∑ k, c (Sum.inr (m, k), Sum.inl 0) = 0)
    (hV : ∀ m, ∑ l, c (Sum.inl (m, 0), Sum.inr l) = 0) :
    (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).IsBoundary 1 c := by
  classical
  have hcyc := toric_tensor_cycle c hc.2
  have hH' : ∀ m j, ∑ k, c (Sum.inr (m, k), Sum.inl j) = 0 := fun m j =>
    (toric_hpar c hc.2 m j).trans (hH m)
  have hV' : ∀ m k, ∑ l, c (Sum.inl (m, k), Sum.inr l) = 0 := fun m k =>
    (toric_vpar c hc.2 m k).trans (hV m)
  have hw : ∀ m j, ∃ x : Fin (n + 1) → ZMod 2,
      ∀ k, ∑ k', cycMat (n + 1) k k' * x k' = c (Sum.inr (m, k), Sum.inl j) :=
    fun m j => cyc_image _ (hH' m j)
  choose w hw using hw
  let u' : Fin M → Fin (n + 1) → Fin (n + 1) → ZMod 2 := fun m k l =>
    c (Sum.inl (m, k), Sum.inr l) + ∑ j, cycMat (n + 1) l j * w m j k
  have hu'ker : ∀ m l k, ∑ k', cycMat (n + 1) k k' * u' m k' l = 0 := by
    intro m l k
    simp only [u', mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun k' j => cycMat (n + 1) k k' * (cycMat (n + 1) l j * w m j k'))]
    have : ∀ j, ∑ k', cycMat (n + 1) k k' * (cycMat (n + 1) l j * w m j k') =
        cycMat (n + 1) l j * c (Sum.inr (m, k), Sum.inl j) := by
      intro j
      rw [← hw m j k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k' _ => by ring
    simp only [this]
    exact hcyc m k l
  have hu'const : ∀ m l k, u' m k l = u' m 0 l := fun m l =>
    cyc_ker_const (fun k => u' m k l) (hu'ker m l)
  have hu'par : ∀ m, ∑ l, u' m 0 l = 0 := by
    intro m
    simp only [u', Finset.sum_add_distrib, hV' m 0, zero_add]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, cycMat_col_sum, zero_mul, Finset.sum_const_zero]
  have ht : ∀ m, ∃ x : Fin (n + 1) → ZMod 2, ∀ l, ∑ j, cycMat (n + 1) l j * x j = u' m 0 l :=
    fun m => cyc_image _ (hu'par m)
  choose t ht using ht
  let Y : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2 := fun x =>
    (Sum.elim (fun pm : Fin M × Fin (n + 1) =>
      (Sum.elim (fun j => w pm.1 j pm.2 + t pm.1 j) (fun _ => 0) :
        Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2) x.2)
      (fun _ => 0) : (Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1)) → ZMod 2) x.1
  refine ⟨Y, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, v⟩ := x
    rcases p with pm | q <;> rcases v with j | l
    · rfl
    · exact absurd rfl hx
    · exact absurd rfl hx
    · exact absurd rfl hx
  · funext x
    obtain ⟨p, v⟩ := x
    rw [tensor_bd_mulVec]
    rcases p with ⟨m, k⟩ | ⟨m, k⟩ <;> rcases v with j | l
    · -- degree 2: both sides vanish
      have h0 : c (Sum.inl (m, k), Sum.inl j) = 0 := by
        by_contra h
        have h1 := hc.1 _ h
        have h2 : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).deg
            (Sum.inl (m, k), Sum.inl j) = 1 + 1 := rfl
        rw [h2] at h1
        norm_num at h1
      rw [h0, toric_bd_row_inl, cyc_bd_row_inl, add_zero]
    · -- (bit, check)
      rw [toric_bd_row_inl, cyc_bd_row_inr, zero_add]
      show c (Sum.inl (m, k), Sum.inr l) = ∑ j, cycMat (n + 1) l j * (w m j k + t m j)
      simp only [mul_add, Finset.sum_add_distrib, ht m l]
      rw [← hu'const m l k]
      exact zmod2_cancel _ _
    · -- (check, bit)
      rw [toric_bd_row_inr, cyc_bd_row_inl, add_zero]
      show c (Sum.inr (m, k), Sum.inl j) = ∑ k', cycMat (n + 1) k k' * (w m j k' + t m j)
      simp only [mul_add, Finset.sum_add_distrib, hw m j k, ← Finset.sum_mul, cycMat_row_sum,
        zero_mul, add_zero]
    · -- degree 0: both sides vanish
      have h0 : c (Sum.inr (m, k), Sum.inr l) = 0 := by
        by_contra h
        have h1 := hc.1 _ h
        have h2 : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).deg
            (Sum.inr (m, k), Sum.inr l) = 0 + 0 := rfl
        rw [h2] at h1
        norm_num at h1
      rw [h0, toric_bd_row_inr, cyc_bd_row_inr]
      simp [Y]


lemma sigma_bdT_mulVec {t : ℕ} (G : Fin t → BasedComplex) (v : (sigmaComplex G).Cell → ZMod 2)
    (i : Fin t) (a : (G i).Cell) :
    (sigmaComplex G).bd.transpose.mulVec v ⟨i, a⟩ =
      (G i).bd.transpose.mulVec (fun b => v ⟨i, b⟩) a := by
  show (Matrix.blockDiagonal' fun j => (G j).bd).transpose.mulVec v ⟨i, a⟩ = _
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma sumMap_matT_mulVec {t : ℕ} {G : Fin t → BasedComplex} {C : BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (y : C.Cell → ZMod 2) (i : Fin t) (a : (G i).Cell) :
    (sumMap g).mat.transpose.mulVec y ⟨i, a⟩ = (g i).mat.transpose.mulVec y a := rfl

/-- A family of `N` vectors with disjoint column supports, each pairing to `1` with `z`,
forces `N ≤ |z|`. -/
lemma wt_ge_of_family {X : Type} [Fintype X] [DecidableEq X] (z : X → ZMod 2) (N : ℕ)
    (W : Fin N → X → ZMod 2) (kc : X → Fin N) (hW : ∀ j, W j ⬝ᵥ z = 1)
    (hsupp : ∀ j p, W j p ≠ 0 → kc p = j) : N ≤ wt z := by
  classical
  have hex : ∀ j, ∃ p, z p ≠ 0 ∧ kc p = j := by
    intro j
    have h1 : W j ⬝ᵥ z ≠ 0 := by rw [hW j]; exact one_ne_zero
    obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    exact ⟨p, right_ne_zero_of_mul hp, hsupp j p (left_ne_zero_of_mul hp)⟩
  choose p hpz hpd using hex
  unfold wt
  have hcard := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin N)))
    (t := Finset.univ.filter fun a => z a ≠ 0) p
    (fun k _ => by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]; exact hpz k)
    (fun j _ k _ hjk => by
      have := hpd j
      rw [hjk, hpd k] at this
      exact this.symm)
  simpa using hcard

/-- `g_0ᵀ 1_m` is a coboundary of the gadget complex when `H_0(G) = 0`. -/
lemma gamma_exists {G : BasedComplex} {M d : ℕ} (g : ChainMap G (toricCopies M d))
    (hH0 : G.HomologyVanishes 0) (m : Fin M) :
    ∃ γ : G.Cell → ZMod 2, g.mat.transpose.mulVec
      (Sum.elim 0 (fun p => if p.1 = m then 1 else 0) : (toricCopies M d).Cell → ZMod 2) =
        G.bd.transpose.mulVec γ := by
  classical
  let one_m : (toricCopies M d).Cell → ZMod 2 := Sum.elim 0 (fun p => if p.1 = m then 1 else 0)
  have hC'one : (toricCopies M d).bd.transpose.mulVec one_m = 0 := toric_onesT m
  have hone_deg : ∀ q, one_m q ≠ 0 → (toricCopies M d).deg q = 0 := by
    rintro (q | q) hq
    · exact absurd rfl hq
    · rfl
  exact mem_range_transpose G.bd (g.mat.transpose.mulVec one_m) (by
    intro w hw
    let w0 : G.Cell → ZMod 2 := fun e => if G.deg e = 0 then w e else 0
    have hw0ch : G.IsChain 0 w0 := by
      intro e he; by_contra hc; exact he (if_neg hc)
    have hbw0 : G.bd.mulVec w0 = 0 := by
      funext e'
      have h0 := congrFun hw e'
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0 ⊢
      by_cases he' : G.deg e' + 1 = 0
      · rw [← h0]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [w0, if_pos (by omega : G.deg e = 0)]
      · refine Finset.sum_eq_zero fun e _ => ?_
        by_cases hbe : G.bd e' e = 0
        · simp [hbe]
        · have := G.bd_deg e' e hbe
          simp only [w0, if_neg (by omega : ¬ G.deg e = 0), mul_zero]
    obtain ⟨s, _, hws⟩ := hH0 w0 ⟨hw0ch, hbw0⟩
    have h1 : (g.mat.transpose.mulVec one_m) ⬝ᵥ w = one_m ⬝ᵥ g.mat.mulVec w := by
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    have h2 : one_m ⬝ᵥ g.mat.mulVec w = one_m ⬝ᵥ g.mat.mulVec w0 := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : one_m q = 0
      · rw [hq, zero_mul, zero_mul]
      · congr 1
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hgu : g.mat q u = 0
        · simp [hgu]
        · have h3 := g.mat_deg q u hgu
          rw [hone_deg q hq] at h3
          simp only [w0, if_pos h3.symm]
    rw [h1, h2, hws, Matrix.mulVec_mulVec, ← g.comm, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC'one, zero_dotProduct])

lemma cyc_twoTerm (d : ℕ) : IsTwoTerm (cycComplex d) := by
  intro v
  rcases v with j | l
  · exact Or.inl rfl
  · exact Or.inr rfl


/-- Type-H family: a nonzero horizontal parity of copy `m` forces weight `≥ d`. -/
lemma caseH {M n t : ℕ} {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) (toricCopies M (n + 1)))
    (hH0 : ∀ i, (G i).HomologyVanishes 0)
    (z : (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2)
    (x' : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2)
    (hx' : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.mulVec x' = 0)
    (hpair : ∀ W : (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2,
      (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).bd.transpose.mulVec W = 0 →
        W ⬝ᵥ z = W ⬝ᵥ (Sum.elim 0 x' :
          (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2))
    (m : Fin M) (hm : ∑ k, x' (Sum.inr (m, k), Sum.inl 0) = 1) : n + 1 ≤ wt z := by
  classical
  choose γ hγ using fun i => gamma_exists (g i) (hH0 i) m
  let one_m : (toricCopies M (n + 1)).Cell → ZMod 2 :=
    Sum.elim 0 (fun p => if p.1 = m then 1 else 0)
  have hC'one : (toricCopies M (n + 1)).bd.transpose.mulVec one_m = 0 := toric_onesT m
  let e : Fin (n + 1) → (cycComplex (n + 1)).Cell → ZMod 2 := fun j =>
    (Sum.elim (fun i => if i = j then 1 else 0) 0 : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2)
  have hDe : ∀ j, (cycComplex (n + 1)).bd.transpose.mulVec (e j) = 0 := fun j => cyc_bitT' j
  let αW : Fin (n + 1) → (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).Cell → ZMod 2 :=
    fun j x => γ x.1 x.2.1 * e j x.2.2
  let βW : Fin (n + 1) → (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2 :=
    fun j p => one_m p.1 * e j p.2
  let W : Fin (n + 1) →
      (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2 :=
    fun j => Sum.elim (αW j) (βW j)
  have hWcocyc : ∀ j, (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).bd.transpose.mulVec
      (W j) = 0 := by
    intro j
    have hX : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).bd.transpose.mulVec (αW j) +
        (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.transpose.mulVec (βW j) = 0 := by
      funext x
      obtain ⟨i, a⟩ := x
      have e1 := sigma_bdT_mulVec (fun i => tensor (G i) (cycComplex (n + 1))) (αW j) i a
      have e2 := sumMap_matT_mulVec (fun i => (g i).tensorId (cycComplex (n + 1))) (βW j) i a
      refine (congrArg₂ (· + ·) e1 e2).trans ?_
      obtain ⟨u, v⟩ := a
      have h1 := tensor_bdT_mulVec (G := G i) (D := cycComplex (n + 1)) (fun b => αW j ⟨i, b⟩) u v
      have h2 := tensorId_matT_mulVec (D := cycComplex (n + 1)) (g i) (βW j) u v
      refine (congrArg₂ (· + ·) h1 h2).trans ?_
      show (G i).bd.transpose.mulVec (fun u' => γ i u' * e j v) u +
        (cycComplex (n + 1)).bd.transpose.mulVec (fun v' => γ i u * e j v') v +
        (g i).mat.transpose.mulVec (fun q => one_m q * e j v) u = 0
      rw [mulVec_mul_const, mulVec_const_mul, mulVec_mul_const, hDe j, ← hγ i]
      simp only [Pi.zero_apply, mul_zero, add_zero]
      exact CharTwo.add_self_eq_zero _
    have hY : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.transpose.mulVec (βW j) =
        0 := by
      funext p
      obtain ⟨q, v⟩ := p
      have h1 := tensor_bdT_mulVec (βW j) q v
      show (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.transpose.mulVec (βW j) (q, v)
        = 0
      rw [h1]
      show (toricCopies M (n + 1)).bd.transpose.mulVec (fun q' => one_m q' * e j v) q +
        (cycComplex (n + 1)).bd.transpose.mulVec (fun v' => one_m q * e j v') v = 0
      rw [mulVec_mul_const, mulVec_const_mul, hC'one, hDe j]
      simp
    have := cone_bdT_mulVec (sumMap fun i => (g i).tensorId (cycComplex (n + 1))) (αW j) (βW j)
    rw [hX, hY] at this
    exact this.trans Sum.elim_zero_zero
  have hWz : ∀ j, W j ⬝ᵥ z = 1 := by
    intro j
    rw [hpair (W j) (hWcocyc j)]
    rw [← toric_hpar x' hx' m j] at hm
    refine Eq.trans ?_ hm
    simp only [dotProduct]
    rw [sum_cone']
    simp only [W, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add]
    rw [sum_tensor', sum_toric']
    simp only [sum_cyc', βW, one_m, e, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · simp
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j' _ => ?_
      simp [hm']
    · simp
  let kc : (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → Fin (n + 1) :=
    Sum.elim (fun x => (Sum.elim id id : Fin (n + 1) ⊕ Fin (n + 1) → Fin (n + 1)) x.2.2)
      (fun p => (Sum.elim id id : Fin (n + 1) ⊕ Fin (n + 1) → Fin (n + 1)) p.2)
  refine wt_ge_of_family z (n + 1) W kc hWz ?_
  intro j p hp
  rcases p with ⟨i, u, v⟩ | ⟨q, v⟩
  · have hv : e j v ≠ 0 := right_ne_zero_of_mul hp
    rcases v with j' | l
    · show j' = j
      by_contra h; exact hv (by simp [e, h])
    · exact absurd rfl hv
  · have hv : e j v ≠ 0 := right_ne_zero_of_mul hp
    rcases v with j' | l
    · show j' = j
      by_contra h; exact hv (by simp [e, h])
    · exact absurd rfl hv


/-- Type-V family: a vertical parity detected by `ρ ∈ B^⊥` forces weight `≥ d`. -/
lemma caseV {M n t : ℕ} (b : Fin t → Fin M → ZMod 2) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) (toricCopies M (n + 1)))
    (hB15 : ∀ i, CondB15 (g i) (orthSubspace b))
    (z : (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2)
    (x' : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2)
    (hx' : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.mulVec x' = 0)
    (hpair : ∀ W : (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2,
      (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).bd.transpose.mulVec W = 0 →
        W ⬝ᵥ z = W ⬝ᵥ (Sum.elim 0 x' :
          (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2))
    (ρ : Fin M → ZMod 2) (hρ : ρ ∈ orthSubspace b)
    (h1 : ∑ m, ρ m * ∑ l, x' (Sum.inl (m, 0), Sum.inr l) = 1) : n + 1 ≤ wt z := by
  classical
  let X : Fin (n + 1) → (toricCopies M (n + 1)).Cell → ZMod 2 := fun k =>
    (Sum.elim (fun p : Fin M × Fin (n + 1) => ρ p.1 * (Pi.single k 1 : Fin (n + 1) → ZMod 2) p.2) 0 :
      (Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1)) → ZMod 2)
  let oneD : (cycComplex (n + 1)).Cell → ZMod 2 :=
    (Sum.elim 0 (fun _ => 1) : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2)
  have hXcoc : ∀ k, (toricCopies M (n + 1)).bd.transpose.mulVec (X k) = 0 := fun k =>
    toric_bitT _
  have hDone : (cycComplex (n + 1)).bd.transpose.mulVec oneD = 0 := cyc_checksT
  have hgX : ∀ i k, (g i).mat.transpose.mulVec (X k) = 0 := fun i k => hB15 i ρ hρ k
  let βV : Fin (n + 1) → (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2 :=
    fun k p => X k p.1 * oneD p.2
  let W : Fin (n + 1) →
      (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2 := fun k =>
    Sum.elim (0 : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).Cell → ZMod 2) (βV k)
  have hWcocyc : ∀ k, (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).bd.transpose.mulVec
      (W k) = 0 := by
    intro k
    have hX : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).bd.transpose.mulVec
        (0 : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).Cell → ZMod 2) +
        (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.transpose.mulVec (βV k) = 0 := by
      rw [Matrix.mulVec_zero, zero_add]
      funext x
      obtain ⟨i, a⟩ := x
      have e2 := sumMap_matT_mulVec (fun i => (g i).tensorId (cycComplex (n + 1))) (βV k) i a
      refine e2.trans ?_
      obtain ⟨u, v⟩ := a
      have h2 := tensorId_matT_mulVec (D := cycComplex (n + 1)) (g i) (βV k) u v
      refine h2.trans ?_
      show (g i).mat.transpose.mulVec (fun q => X k q * oneD v) u = 0
      rw [mulVec_mul_const, hgX i k]
      simp
    have hY : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.transpose.mulVec (βV k) =
        0 := by
      funext p
      obtain ⟨q, v⟩ := p
      have h1 := tensor_bdT_mulVec (βV k) q v
      show (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.transpose.mulVec (βV k) (q, v)
        = 0
      rw [h1]
      show (toricCopies M (n + 1)).bd.transpose.mulVec (fun q' => X k q' * oneD v) q +
        (cycComplex (n + 1)).bd.transpose.mulVec (fun v' => X k q * oneD v') v = 0
      rw [mulVec_mul_const, mulVec_const_mul, hXcoc k, hDone]
      simp
    have := cone_bdT_mulVec (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))
      (0 : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).Cell → ZMod 2) (βV k)
    rw [hX, hY] at this
    exact this.trans Sum.elim_zero_zero
  have hWz : ∀ k, W k ⬝ᵥ z = 1 := by
    intro k
    rw [hpair (W k) (hWcocyc k)]
    refine Eq.trans ?_ h1
    simp only [dotProduct]
    rw [sum_cone']
    simp only [W, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
      zero_add]
    rw [sum_tensor', sum_toric']
    simp only [sum_cyc', βV, X, oneD, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero, zero_add, mul_one]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Finset.sum_eq_single k]
    · rw [← toric_vpar x' hx' m' k, Finset.mul_sum]
      simp
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun l _ => ?_
      simp [Pi.single_apply, hk']
    · simp
  let kc : (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → Fin (n + 1) :=
    Sum.elim (fun _ => 0) (fun p => (Sum.elim (fun q => q.2) (fun q => q.2) :
      (Fin M × Fin (n + 1)) ⊕ (Fin M × Fin (n + 1)) → Fin (n + 1)) p.1)
  refine wt_ge_of_family z (n + 1) W kc hWz ?_
  intro k p hp
  rcases p with x | ⟨q, v⟩
  · exact absurd rfl hp
  · have hXq : X k q ≠ 0 := left_ne_zero_of_mul hp
    rcases q with ⟨m', k'⟩ | q
    · have : (Pi.single k 1 : Fin (n + 1) → ZMod 2) k' ≠ 0 := right_ne_zero_of_mul hXq
      show k' = k
      by_contra hk
      exact this (by simp [Pi.single_apply, hk])
    · exact absurd rfl hXq


lemma zmod2_self_add : ∀ a : ZMod 2, a + a = 0 := by decide

lemma pair_bd {X : Type} [Fintype X] (B : Matrix X X (ZMod 2)) (W y : X → ZMod 2)
    (hW : B.transpose.mulVec W = 0) : W ⬝ᵥ B.mulVec y = 0 := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hW, zero_dotProduct]

lemma zmod2_aux : ∀ a b c e : ZMod 2, a + b = c + e → a = b + c + e := by decide

lemma zmod2_aux2 : ∀ a b : ZMod 2, a = (a + b) + b := by decide

/-- If all horizontal parities vanish and every `ρ ∈ B^⊥` misses the vertical parities, the
reduced cycle is a boundary of the compacted code. -/
lemma caseC {M n t : ℕ} (b : Fin t → Fin M → ZMod 2) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) (toricCopies M (n + 1)))
    (hg3 : ∀ i, GadgetCond3 (g i) (bitVec fun p => b i p.1))
    (x' : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2)
    (hx' : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).IsCycle 1 x')
    (hH : ∀ m, ∑ k, x' (Sum.inr (m, k), Sum.inl 0) = 0)
    (hV : ∀ ρ ∈ orthSubspace b, ∑ m, ρ m * ∑ l, x' (Sum.inl (m, 0), Sum.inr l) = 0) :
    ∃ YA : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).Cell → ZMod 2,
    ∃ YT : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2,
      (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).IsChain 1 YA ∧
      (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).IsChain 2 YT ∧
      (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).bd.mulVec YA = 0 ∧
      x' = (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.mulVec YA +
        (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.mulVec YT := by
  classical
  let vpar : Fin M → ZMod 2 := fun m => ∑ l, x' (Sum.inl (m, 0), Sum.inr l)
  obtain ⟨s, hs⟩ := mem_range_transpose (Matrix.of fun i m => b i m) vpar (by
    intro w hw
    have hwo : w ∈ orthSubspace b := by
      intro i
      have := congrFun hw i
      rw [dotProduct_comm]
      simpa [Matrix.mulVec, dotProduct] using this
    rw [dotProduct_comm]
    exact hV w hwo)
  have hs' : ∀ m, vpar m = ∑ i, b i m * s i := fun m => by
    rw [hs]; rfl
  let e0 : (cycComplex (n + 1)).Cell → ZMod 2 :=
    (Sum.elim 0 (fun l => if l = 0 then 1 else 0) : Fin (n + 1) ⊕ Fin (n + 1) → ZMod 2)
  let YA : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).Cell → ZMod 2 := fun x =>
    s x.1 * e0 x.2.2 * (G x.1).onesAt 1 x.2.1
  have hYAch : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).IsChain 1 YA := by
    rintro ⟨i, u, v⟩ h
    have h1 : (G i).onesAt 1 u ≠ 0 := right_ne_zero_of_mul h
    have h2 : e0 v ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
    have hu : (G i).deg u = 1 := by
      by_contra hc; exact h1 (if_neg hc)
    have hv : (cycComplex (n + 1)).deg v = 0 := by
      rcases v with j | l
      · exact absurd rfl h2
      · rfl
    show (G i).deg u + (cycComplex (n + 1)).deg v = 1
    rw [hu, hv]; rfl
  have hbd1 : ∀ i, (G i).bd.mulVec ((G i).onesAt 1) = 0 := fun i =>
    ((hg3 i).2.1 ((G i).onesAt 1) (fun a ha => by by_contra hc; exact ha (if_neg hc))).mpr
      (Or.inr rfl)
  have hDe0 : (cycComplex (n + 1)).bd.mulVec e0 = 0 := by
    funext v
    rcases v with j | l
    · exact cyc_bd_row_inl e0 j
    · show _ = (0 : ZMod 2)
      rw [cyc_bd_row_inr]
      simp [e0]
  have hYAcyc : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).bd.mulVec YA = 0 := by
    funext x
    obtain ⟨i, a⟩ := x
    refine (sigma_bd_mulVec (fun i => tensor (G i) (cycComplex (n + 1))) YA i a).trans ?_
    obtain ⟨u, v⟩ := a
    refine (tensor_bd_mulVec (G := G i) (D := cycComplex (n + 1)) (fun b => YA ⟨i, b⟩) u v).trans ?_
    show (G i).bd.mulVec (fun u' => s i * e0 v * (G i).onesAt 1 u') u +
      (cycComplex (n + 1)).bd.mulVec (fun v' => s i * e0 v' * (G i).onesAt 1 u) v = (0 : ZMod 2)
    have hfun : (fun v' => s i * e0 v' * (G i).onesAt 1 u) =
        fun v' => (s i * (G i).onesAt 1 u) * e0 v' := funext fun v' => by ring
    rw [hfun, mulVec_const_mul, mulVec_const_mul, hbd1 i, hDe0]
    simp
  -- the image of `YA`
  have hFYA : ∀ (p : (toricCopies M (n + 1)).Cell) (v : (cycComplex (n + 1)).Cell),
      (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.mulVec YA (p, v) =
        e0 v * ∑ i, s i * (bitVec fun q => b i q.1 : (toricCopies M (n + 1)).Cell → ZMod 2) p := by
    intro p v
    refine (congrFun (sumMap_mulVec (fun i => (g i).tensorId (cycComplex (n + 1))) YA) (p, v)).trans ?_
    refine (Finset.sum_apply (p, v) Finset.univ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (tensorId_mulVec (D := cycComplex (n + 1)) (g i) (fun b => YA ⟨i, b⟩) p v).trans ?_
    show (g i).mat.mulVec (fun u => (s i * e0 v) * (G i).onesAt 1 u) p = _
    rw [mulVec_const_mul, (hg3 i).2.2]
    ring
  -- the corrected cycle
  let c0 := x' + (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.mulVec YA
  have hc0 : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).IsCycle 1 c0 := by
    refine ⟨chain_add hx'.1 (chain_map _ hYAch), ?_⟩
    simp only [c0, Matrix.mulVec_add, comm_mulVec, hYAcyc, Matrix.mulVec_zero, add_zero]
    exact hx'.2
  have hc0pt : ∀ (p : (toricCopies M (n + 1)).Cell) (v : (cycComplex (n + 1)).Cell),
      c0 (p, v) = x' (p, v) + e0 v * ∑ i, s i *
        (bitVec fun q => b i q.1 : (toricCopies M (n + 1)).Cell → ZMod 2) p := fun p v => by
    show x' (p, v) + (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.mulVec YA (p, v) = _
    rw [hFYA]
  have hH0 : ∀ m, ∑ k, c0 (Sum.inr (m, k), Sum.inl 0) = 0 := by
    intro m
    have e1 : ∑ k, c0 (Sum.inr (m, k), Sum.inl 0) = ∑ k, (x' (Sum.inr (m, k), Sum.inl 0) +
        e0 (Sum.inl 0) * ∑ i, s i *
          (bitVec fun q => b i q.1 : (toricCopies M (n + 1)).Cell → ZMod 2) (Sum.inr (m, k))) :=
      Finset.sum_congr rfl fun k _ => hc0pt _ _
    rw [e1, Finset.sum_add_distrib, hH m]
    simp [e0]
  have hV0 : ∀ m, ∑ l, c0 (Sum.inl (m, 0), Sum.inr l) = 0 := by
    intro m
    have e1 : ∑ l, c0 (Sum.inl (m, 0), Sum.inr l) = ∑ l, (x' (Sum.inl (m, 0), Sum.inr l) +
        e0 (Sum.inr l) * ∑ i, s i *
          (bitVec fun q => b i q.1 : (toricCopies M (n + 1)).Cell → ZMod 2) (Sum.inl (m, 0))) :=
      Finset.sum_congr rfl fun l _ => hc0pt _ _
    have h2 : ∑ l, e0 (Sum.inr l) * ∑ i, s i *
        (bitVec fun q => b i q.1 : (toricCopies M (n + 1)).Cell → ZMod 2) (Sum.inl (m, 0)) =
        vpar m := by
      rw [hs' m]
      simp only [e0, Sum.elim_inr, bitVec, Sum.elim_inl, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [e1, Finset.sum_add_distrib, h2]
    exact zmod2_self_add _
  obtain ⟨YT, hYT2, hYT⟩ := toric_complete c0 hc0 hH0 hV0
  refine ⟨YA, YT, hYAch, by simpa using hYT2, hYAcyc, ?_⟩
  rw [← hYT]
  funext q
  simp only [c0, Pi.add_apply]
  exact zmod2_cancel _ _

end P10

open P10 in
/-- Proposition 10 (arXiv:2603.02157v1, p. 28): in the toric setting of Appendix B with `t`
surgeries measuring `((b_i ⊗ 1_d) ⊗ e_l, 0)`, `b_1, …, b_t ∈ 𝔽₂^M` linearly independent, each
gadget satisfying gadget conditions 2-4 and (B15) for `B^⊥ = span{b_1, …, b_t}^⊥`, the
compacted code `cone(f̄)`, `f̄ = Σ_i f′[i]`, `f[i] = g[i] ⊗ id_D`, has `d_1(cone(f̄)) ≥ d`. -/
theorem solution {M d t : ℕ} (b : Fin t → Fin M → ZMod 2)
    (hb : LinearIndependent (ZMod 2) b) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) (toricCopies M d)) (w : ℕ)
    (hg : ∀ i, IsToricGadget (g i) (b i) w) (hB15 : ∀ i, CondB15 (g i) (orthSubspace b)) :
    (d : ℕ∞) ≤ (compactedCode fun i => (g i).tensorId (cycComplex d)).sysDist 1 := by
  classical
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  refine le_iInf₂ fun z hz => ?_
  obtain ⟨hzc, hznb⟩ := hz
  suffices h : n + 1 ≤ wt z by exact_mod_cast h
  change (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).IsCycle 1 z at hzc
  change ¬ (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).IsBoundary 1 z at hznb
  let α : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).Cell → ZMod 2 :=
    fun a => z (Sum.inl a)
  let x : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).Cell → ZMod 2 :=
    fun q => z (Sum.inr q)
  have hzsplit : z = (Sum.elim α x :
      (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2) :=
    elim_split _ z
  have hbdz := cone_bd_mulVec (sumMap fun i => (g i).tensorId (cycComplex (n + 1))) α x
  rw [← hzsplit, hzc.2] at hbdz
  have hαcyc : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).bd.mulVec α = 0 := by
    funext a
    exact (congrFun hbdz (Sum.inl a)).symm
  have hxcyc : (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.mulVec α +
      (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.mulVec x = 0 := by
    funext q
    exact (congrFun hbdz (Sum.inr q)).symm
  have hα0 : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).IsChain 0 α := by
    intro a ha
    have h1 := hzc.1 (Sum.inl a) ha
    change (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).deg a + 1 = 1 at h1
    omega
  have hx1 : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).IsChain 1 x := fun q hq =>
    hzc.1 (Sum.inr q) hq
  have hA0 : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).HomologyVanishes 0 :=
    sigma_homologyVanishes _ 0 fun i =>
      tensor_H0 (hg i).1 (cyc_twoTerm (n + 1)) (hg i).2.1.1 (hg i).2.1.2
  obtain ⟨β, hβ, hαβ⟩ := hA0 α ⟨hα0, hαcyc⟩
  have hβ1 : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).IsChain 1 β := by
    simpa using hβ
  let x' := x + (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.mulVec β
  have hx'cyc : (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).IsCycle 1 x' := by
    refine ⟨chain_add hx1 (chain_map _ hβ1), ?_⟩
    simp only [x', Matrix.mulVec_add, comm_mulVec, ← hαβ]
    exact (add_comm _ _).trans hxcyc
  let z0 : (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2 :=
    Sum.elim 0 x'
  have hz' : z = z0 +
      (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).bd.mulVec (Sum.elim β 0) := by
    rw [cone_bd_mulVec, Matrix.mulVec_zero, add_zero, ← hαβ]
    conv_lhs => rw [hzsplit]
    funext p
    rcases p with a | q
    · show α a = 0 + α a
      simp
    · show x q = (x q + (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.mulVec β q) +
        (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.mulVec β q
      exact zmod2_aux2 _ _
  have hpair : ∀ W : (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).Cell → ZMod 2,
      (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).bd.transpose.mulVec W = 0 →
        W ⬝ᵥ z = W ⬝ᵥ z0 := by
    intro W hW
    have h0 : W ⬝ᵥ (cone (sumMap fun i => (g i).tensorId (cycComplex (n + 1)))).bd.mulVec
        (Sum.elim β 0) = 0 := pair_bd _ W _ hW
    rw [hz', dotProduct_add, h0, add_zero]
  by_cases hA : ∃ m, ∑ k, x' (Sum.inr (m, k), Sum.inl 0) ≠ 0
  · obtain ⟨m, hm⟩ := hA
    exact caseH g (fun i => (hg i).2.1.1) z x' hx'cyc.2 hpair m (zmod2_eq_one _ hm)
  · push Not at hA
    by_cases hB : ∃ ρ ∈ orthSubspace b, ∑ m, ρ m * ∑ l, x' (Sum.inl (m, 0), Sum.inr l) ≠ 0
    · obtain ⟨ρ, hρ, h1⟩ := hB
      exact caseV b g hB15 z x' hx'cyc.2 hpair ρ hρ (zmod2_eq_one _ h1)
    · push Not at hB
      exfalso
      obtain ⟨YA, YT, hYA, hYT, hYAc, hx'eq⟩ :=
        caseC b g (fun i => (hg i).2.2.1) x' hx'cyc hA hB
      apply hznb
      refine ⟨Sum.elim (β + YA) YT, ?_, ?_⟩
      · rintro (a | q) h
        · have h' : (β + YA) a ≠ 0 := h
          have h2 := chain_add hβ1 hYA a h'
          show (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).deg a + 1 = 1 + 1
          rw [h2]
        · exact hYT q h
      · have e1 : (sigmaComplex fun i => tensor (G i) (cycComplex (n + 1))).bd.mulVec (β + YA) =
            α := by
          rw [Matrix.mulVec_add, hYAc, add_zero, ← hαβ]
        have e2 : x = (sumMap fun i => (g i).tensorId (cycComplex (n + 1))).mat.mulVec (β + YA) +
            (tensor (toricCopies M (n + 1)) (cycComplex (n + 1))).bd.mulVec YT := by
          rw [Matrix.mulVec_add]
          funext q
          have h3 := congrFun hx'eq q
          simp only [x', Pi.add_apply] at h3 ⊢
          exact zmod2_aux _ _ _ _ h3
        rw [cone_bd_mulVec, e1, ← e2]
        exact hzsplit
