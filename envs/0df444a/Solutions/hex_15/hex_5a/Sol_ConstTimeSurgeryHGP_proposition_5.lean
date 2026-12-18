-- Prove2me | solution 1 for ConstTimeSurgeryHGP.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:54:07.08024+00:00
-- url     : https://prove2.me/submissions/fe561db7-197f-460f-94c9-e118f2d5c916

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget
import Theorems.hex_f5.hex_c5.Thm_ConstTimeSurgeryHGP_lemma_5
import Theorems.hex_1f.hex_2d.Thm_ConstTimeSurgeryHGP_proposition_2
import Theorems.hex_d5.hex_74.Thm_ConstTimeSurgeryHGP_proposition_3
import Theorems.hex_28.hex_87.Thm_ConstTimeSurgeryHGP_proposition_4

open ConstTimeSurgeryHGP
open scoped Kronecker

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Prop5Aux

open BasedComplex

/-! ### Basic facts -/

lemma zmod2_eq_one (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  revert x hx; decide

lemma zmod2_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide

lemma two_add_self {X : Type} (u : X → ZMod 2) : u + u = 0 := by
  funext p; exact CharTwo.add_self_eq_zero (u p)

lemma wt_eq_sum {X : Type} [Fintype X] (x : X → ZMod 2) :
    wt x = ∑ a, if x a ≠ 0 then 1 else 0 := by
  unfold wt; rw [Finset.card_filter]

lemma chain_add {X : BasedComplex} {k : ℤ} {u v : X.Cell → ZMod 2} (hu : X.IsChain k u)
    (hv : X.IsChain k v) : X.IsChain k (u + v) := by
  intro p hp
  by_cases h : u p = 0
  · have : v p ≠ 0 := by simpa [h] using hp
    exact hv p this
  · exact hu p h

lemma boundary_chain (X : BasedComplex) (k : ℤ) (y : X.Cell → ZMod 2) (hy : X.IsChain k y) :
    X.IsChain (k - 1) (X.bd.mulVec y) := by
  intro e he
  obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 : X.bd e e' ≠ 0 := left_ne_zero_of_mul he'
  have h2 : y e' ≠ 0 := right_ne_zero_of_mul he'
  have := X.bd_deg e e' h1
  rw [hy e' h2] at this
  omega

lemma coboundary_chain (X : BasedComplex) (k : ℤ) (y : X.Cell → ZMod 2) (hy : X.IsChain k y) :
    X.IsChain (k + 1) (X.bd.transpose.mulVec y) := by
  intro e he
  obtain ⟨e', _, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  have h1 : X.bd e' e ≠ 0 := left_ne_zero_of_mul he'
  have h2 : y e' ≠ 0 := right_ne_zero_of_mul he'
  have := X.bd_deg e' e h1
  rw [hy e' h2] at this
  omega

lemma bd_bd (X : BasedComplex) (y : X.Cell → ZMod 2) : X.bd.mulVec (X.bd.mulVec y) = 0 := by
  rw [Matrix.mulVec_mulVec, X.bd_sq, Matrix.zero_mulVec]

lemma zero_isBoundary (X : BasedComplex) (i : ℤ) : X.IsBoundary i 0 :=
  ⟨0, fun a h => absurd rfl h, by rw [Matrix.mulVec_zero]⟩

lemma zero_isCoboundary (X : BasedComplex) (i : ℤ) : X.IsCoboundary i 0 :=
  ⟨0, fun a h => absurd rfl h, by rw [Matrix.mulVec_zero]⟩

lemma isBoundary_add {X : BasedComplex} {i : ℤ} {x y : X.Cell → ZMod 2} (hx : X.IsBoundary i x)
    (hy : X.IsBoundary i y) : X.IsBoundary i (x + y) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨u + v, chain_add hu hv, by rw [Matrix.mulVec_add]⟩

/-- A cocycle pairs to zero with a boundary. -/
lemma cocycle_dot_boundary {X : BasedComplex} {i : ℤ} {α x : X.Cell → ZMod 2}
    (hα : X.IsCocycle i α) (hx : X.IsBoundary i x) : α ⬝ᵥ x = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hα.2, zero_dotProduct]

/-- A coboundary pairs to zero with a cycle. -/
lemma coboundary_dot_cycle {X : BasedComplex} {i : ℤ} {y ξ : X.Cell → ZMod 2}
    (hy : X.IsCoboundary i y) (hξ : X.IsCycle i ξ) : y ⬝ᵥ ξ = 0 := by
  obtain ⟨w, -, rfl⟩ := hy
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hξ.2, zero_dotProduct]

/-! ### Linear algebra over `𝔽₂` -/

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

/-- Every square matrix over `𝔽₂` has a generalized inverse: `H T H = H`. -/
lemma exists_gen_inv {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n (ZMod 2)) :
    ∃ T : Matrix n n (ZMod 2), H * T * H = H := by
  classical
  set f := Matrix.toLin' H with hf
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    (LinearMap.range_rangeRestrict f)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range f).subtype
    (Submodule.ker_subtype _)
  refine ⟨LinearMap.toMatrix' (s ∘ₗ p), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', ← hf]
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply]
  have h1 : p (f x) = f.rangeRestrict x := by
    have := LinearMap.congr_fun hp (f.rangeRestrict x)
    rw [LinearMap.comp_apply, LinearMap.id_apply] at this
    exact this
  have h2 : f.rangeRestrict (s (f.rangeRestrict x)) = f.rangeRestrict x := by
    have := LinearMap.congr_fun hs (f.rangeRestrict x)
    rw [LinearMap.comp_apply, LinearMap.id_apply] at this
    exact this
  rw [h1]
  have h3 := congrArg Subtype.val h2
  simpa using h3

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

/-! ### The dual complex -/

/-- The dual complex: same cells, negated degrees, transposed boundary. -/
abbrev dual (X : BasedComplex) : BasedComplex where
  Cell := X.Cell
  deg a := - X.deg a
  bd := X.bd.transpose
  bd_deg := by
    intro a b h
    rw [Matrix.transpose_apply] at h
    have := X.bd_deg b a h
    omega
  bd_sq := by
    rw [← Matrix.transpose_mul, X.bd_sq, Matrix.transpose_zero]

lemma dual_isChain (X : BasedComplex) (i : ℤ) (x : X.Cell → ZMod 2) :
    (dual X).IsChain i x ↔ X.IsChain (-i) x := by
  constructor
  · intro h a ha; have := h a ha; change -X.deg a = i at this; omega
  · intro h a ha; have := h a ha; change -X.deg a = i; omega

lemma dual_isCycle (X : BasedComplex) (i : ℤ) (x : X.Cell → ZMod 2) :
    (dual X).IsCycle i x ↔ X.IsCocycle (-i) x := by
  unfold BasedComplex.IsCycle BasedComplex.IsCocycle
  rw [dual_isChain]

lemma dual_isCocycle (X : BasedComplex) (i : ℤ) (x : X.Cell → ZMod 2) :
    (dual X).IsCocycle i x ↔ X.IsCycle (-i) x := by
  unfold BasedComplex.IsCycle BasedComplex.IsCocycle
  rw [dual_isChain]
  rfl

lemma dual_isBoundary (X : BasedComplex) (i : ℤ) (x : X.Cell → ZMod 2) :
    (dual X).IsBoundary i x ↔ X.IsCoboundary (-i) x := by
  unfold BasedComplex.IsBoundary BasedComplex.IsCoboundary
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y, ?_, hxy⟩
    rw [dual_isChain] at hy
    convert hy using 2; ring
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y, ?_, hxy⟩
    rw [dual_isChain]
    convert hy using 2; ring

lemma dual_isCoboundary (X : BasedComplex) (i : ℤ) (x : X.Cell → ZMod 2) :
    (dual X).IsCoboundary i x ↔ X.IsBoundary (-i) x := by
  unfold BasedComplex.IsBoundary BasedComplex.IsCoboundary
  constructor
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y, ?_, hxy⟩
    rw [dual_isChain] at hy
    convert hy using 2; ring
  · rintro ⟨y, hy, hxy⟩
    refine ⟨y, ?_, hxy⟩
    rw [dual_isChain]
    convert hy using 2; ring

lemma cosysDist_eq (X : BasedComplex) (k : ℤ) : X.cosysDist k = (dual X).sysDist (-k) := by
  unfold BasedComplex.cosysDist BasedComplex.sysDist
  congr 1; funext x
  rw [dual_isCycle, dual_isBoundary, neg_neg]

/-- If `x` is an `i`-chain which is not an `i`-boundary, some `i`-cocycle pairs nontrivially
with it. -/
lemma exists_cocycle_pairing (X : BasedComplex) (i : ℤ) (x : X.Cell → ZMod 2)
    (hx : X.IsChain i x) (hnb : ¬ X.IsBoundary i x) :
    ∃ α, X.IsCocycle i α ∧ α ⬝ᵥ x ≠ 0 := by
  by_contra h
  push Not at h
  apply hnb
  obtain ⟨y, hy, hxy⟩ := exists_coboundary (dual X) (-i) x ((dual_isChain X (-i) x).2
    (by rw [neg_neg]; exact hx)) (by
      intro w hw hbw
      rw [dotProduct_comm]
      apply h
      have : (dual X).IsCycle (-i) w := ⟨hw, hbw⟩
      rw [dual_isCycle, neg_neg] at this
      exact this)
  refine ⟨y, ?_, ?_⟩
  · rw [dual_isChain] at hy
    convert hy using 2; ring
  · exact hxy

/-- If `y` is an `i`-chain which is not an `i`-coboundary, some `i`-cycle pairs nontrivially
with it. -/
lemma exists_cycle_pairing (X : BasedComplex) (i : ℤ) (y : X.Cell → ZMod 2)
    (hy : X.IsChain i y) (hnb : ¬ X.IsCoboundary i y) :
    ∃ ξ, X.IsCycle i ξ ∧ y ⬝ᵥ ξ ≠ 0 := by
  by_contra h
  push Not at h
  apply hnb
  exact exists_coboundary X i y hy (fun w hw hbw => h w ⟨hw, hbw⟩)

/-! ### Based isomorphisms -/

def BasedIso.symm' {X Y : BasedComplex} (φ : BasedIso X Y) : BasedIso Y X where
  e := φ.e.symm
  deg_eq b := by
    have := φ.deg_eq (φ.e.symm b)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  bd_eq a b := by
    have := φ.bd_eq (φ.e.symm a) (φ.e.symm b)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    exact this.symm

def BasedIso.dual' {X Y : BasedComplex} (φ : BasedIso X Y) : BasedIso (dual X) (dual Y) where
  e := φ.e
  deg_eq a := by
    change -Y.deg (φ.e a) = -X.deg a
    rw [φ.deg_eq]
  bd_eq a b := by
    change Y.bd (φ.e b) (φ.e a) = X.bd b a
    exact φ.bd_eq b a

lemma wt_comp_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (x : α → ZMod 2) :
    wt (x ∘ e.symm) = wt x := by
  rw [wt_eq_sum, wt_eq_sum]
  exact Fintype.sum_equiv e.symm _ _ (fun b => rfl)

lemma mulVec_comp_iso {X Y : BasedComplex} (φ : BasedIso X Y) (x : X.Cell → ZMod 2) :
    Y.bd.mulVec (x ∘ φ.e.symm) = (X.bd.mulVec x) ∘ φ.e.symm := by
  funext b
  simp only [Matrix.mulVec, dotProduct, Function.comp]
  rw [← Equiv.sum_comp φ.e]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Equiv.symm_apply_apply]
  have := φ.bd_eq (φ.e.symm b) a
  rw [Equiv.apply_symm_apply] at this
  rw [this]

lemma mulVecT_comp_iso {X Y : BasedComplex} (φ : BasedIso X Y) (x : X.Cell → ZMod 2) :
    Y.bd.transpose.mulVec (x ∘ φ.e.symm) = (X.bd.transpose.mulVec x) ∘ φ.e.symm := by
  funext b
  simp only [Matrix.mulVec, dotProduct, Function.comp, Matrix.transpose_apply]
  rw [← Equiv.sum_comp φ.e]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Equiv.symm_apply_apply]
  have := φ.bd_eq a (φ.e.symm b)
  rw [Equiv.apply_symm_apply] at this
  rw [this]

lemma isChain_comp_iso {X Y : BasedComplex} (φ : BasedIso X Y) (i : ℤ) (x : X.Cell → ZMod 2)
    (hx : X.IsChain i x) : Y.IsChain i (x ∘ φ.e.symm) := by
  intro b hb
  have h := φ.deg_eq (φ.e.symm b)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  exact hx _ hb

lemma sysDist_le_of_iso {X Y : BasedComplex} (φ : BasedIso X Y) (k : ℤ) :
    Y.sysDist k ≤ X.sysDist k := by
  unfold BasedComplex.sysDist
  refine le_iInf₂ fun x hx => ?_
  obtain ⟨⟨hch, hcyc⟩, hnb⟩ := hx
  refine (iInf₂_le (x ∘ φ.e.symm) ⟨⟨isChain_comp_iso φ k x hch, ?_⟩, ?_⟩).trans
    (le_of_eq (by rw [wt_comp_equiv]))
  · rw [mulVec_comp_iso, hcyc]; rfl
  · rintro ⟨y, hy, hxy⟩
    apply hnb
    refine ⟨y ∘ φ.e, ?_, ?_⟩
    · intro a ha
      have := hy _ ha
      rw [φ.deg_eq] at this
      exact this
    · have h1 := mulVec_comp_iso φ (y ∘ φ.e)
      have h2 : (y ∘ φ.e) ∘ φ.e.symm = y := by funext b; simp
      rw [h2, ← hxy] at h1
      funext a
      have := congrFun h1 (φ.e a)
      simpa using this

lemma cosysDist_le_of_iso {X Y : BasedComplex} (φ : BasedIso X Y) (k : ℤ) :
    Y.cosysDist k ≤ X.cosysDist k := by
  rw [cosysDist_eq, cosysDist_eq]
  exact sysDist_le_of_iso (BasedIso.dual' φ) (-k)


/-! ### Tensor products -/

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

lemma sum_tensor' {G D : BasedComplex} {M : Type} [AddCommMonoid M] (f : (tensor G D).Cell → M) :
    ∑ p, f p = ∑ u : G.Cell, ∑ v : D.Cell, f (u, v) :=
  Fintype.sum_prod_type f

lemma tensor_bdT_mulVec {G D : BasedComplex} (x : (tensor G D).Cell → ZMod 2) (u : G.Cell)
    (v : D.Cell) :
    (tensor G D).bd.transpose.mulVec x (u, v) =
      G.bd.transpose.mulVec (fun u' => x (u', v)) u +
        D.bd.transpose.mulVec (fun v' => x (u, v')) v :=
  kron_bdT_mulVec G.bd D.bd x u v

lemma tensor_bd_mulVec {G D : BasedComplex} (x : (tensor G D).Cell → ZMod 2) (u : G.Cell)
    (v : D.Cell) :
    (tensor G D).bd.mulVec x (u, v) =
      G.bd.mulVec (fun u' => x (u', v)) u + D.bd.mulVec (fun v' => x (u, v')) v :=
  kron_bd_mulVec G.bd D.bd x u v

lemma mulVec_const_mul {n : Type} [Fintype n] (M : Matrix n n (ZMod 2)) (c : ZMod 2)
    (u : n → ZMod 2) (p : n) : M.mulVec (fun p' => c * u p') p = c * M.mulVec u p := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma mulVec_mul_const {n : Type} [Fintype n] (M : Matrix n n (ZMod 2)) (c : ZMod 2)
    (u : n → ZMod 2) (p : n) : M.mulVec (fun p' => u p' * c) p = M.mulVec u p * c := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The dual of a tensor product is the tensor product of the duals. -/
def dualTensorIso (A B : BasedComplex) : BasedIso (dual (tensor A B)) (tensor (dual A) (dual B)) where
  e := Equiv.refl _
  deg_eq p := by
    change -A.deg p.1 + -B.deg p.2 = -(A.deg p.1 + B.deg p.2)
    ring
  bd_eq p q := by
    obtain ⟨u, v⟩ := p
    obtain ⟨u', v'⟩ := q
    change (A.bd.transpose ⊗ₖ (1 : Matrix B.Cell B.Cell (ZMod 2)) +
        (1 : Matrix A.Cell A.Cell (ZMod 2)) ⊗ₖ B.bd.transpose) (u, v) (u', v') =
      (A.bd ⊗ₖ (1 : Matrix B.Cell B.Cell (ZMod 2)) +
        (1 : Matrix A.Cell A.Cell (ZMod 2)) ⊗ₖ B.bd) (u', v') (u, v)
    rw [kron_bd_apply, kron_bd_apply]
    simp only [Matrix.transpose_apply, @eq_comm _ v' v, @eq_comm _ u' u]

/-- Regrouping `⊕_i (G[i] ⊗ D) ≅ (⊕_i G[i]) ⊗ D`. -/
def isoSigmaTensor {t : ℕ} (G : Fin t → BasedComplex) (D : BasedComplex) :
    BasedIso (sigmaComplex (fun i => tensor (G i) D)) (tensor (sigmaComplex G) D) where
  e := { toFun := fun x => (⟨x.1, x.2.1⟩, x.2.2)
         invFun := fun y => ⟨y.1.1, (y.1.2, y.2)⟩
         left_inv := fun x => rfl
         right_inv := fun y => rfl }
  deg_eq x := rfl
  bd_eq x y := by
    obtain ⟨i, a, b⟩ := x
    obtain ⟨i', a', b'⟩ := y
    change (tensor (sigmaComplex G) D).bd ((⟨i, a⟩ : (sigmaComplex G).Cell), b)
      ((⟨i', a'⟩ : (sigmaComplex G).Cell), b') =
      Matrix.blockDiagonal' (fun i => (tensor (G i) D).bd) ⟨i, (a, b)⟩ ⟨i', (a', b')⟩
    by_cases hi : i = i'
    · subst hi
      simp [tensor, sigmaComplex, Matrix.one_apply, Matrix.blockDiagonal'_apply_eq]
    · simp [tensor, sigmaComplex, Matrix.one_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hi, hi]

/-- Isomorphic domains with compatible maps give isomorphic cones. -/
def isoCone {A A' C : BasedComplex} (ψ : BasedIso A A') (f : ChainMap A C) (f' : ChainMap A' C)
    (h : ∀ c a, f'.mat c (ψ.e a) = f.mat c a) : BasedIso (cone f) (cone f') where
  e := Equiv.sumCongr ψ.e (Equiv.refl _)
  deg_eq := by
    rintro (a | c)
    · change A'.deg (ψ.e a) + 1 = A.deg a + 1
      rw [ψ.deg_eq]
    · rfl
  bd_eq := by
    rintro (a | c) (a' | c')
    · exact ψ.bd_eq a a'
    · rfl
    · exact h c a'
    · rfl

/-- The compacted code of the lifted gadgets is isomorphic to `cone(ḡ ⊗ id_D)`. -/
def isoCC {C D : BasedComplex} {t : ℕ} {G : Fin t → BasedComplex} (g : ∀ i, ChainMap (G i) C) :
    BasedIso (cone (sumMap (fun i => (g i).tensorId D))) (cone ((sumMap g).tensorId D)) :=
  isoCone (isoSigmaTensor G D) _ _ (fun c x => rfl)

/-! ### The product of a nontrivial cycle with a nontrivial cycle -/

lemma isChain_congr {X : BasedComplex} {i j : ℤ} {x : X.Cell → ZMod 2} (h : i = j)
    (hx : X.IsChain i x) : X.IsChain j x := h ▸ hx

lemma wt_tensorVec {X Y : BasedComplex} (u : X.Cell → ZMod 2) (v : Y.Cell → ZMod 2) :
    wt (tensorVec u v) = wt u * wt v := by
  rw [wt_eq_sum, wt_eq_sum, wt_eq_sum, sum_tensor', Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [tensorVec]
  by_cases hp : u p = 0 <;> by_cases hq : v q = 0 <;> simp [hp, hq]

lemma wt_single {X : Type} [Fintype X] [DecidableEq X] (q : X) :
    wt (Pi.single q (1 : ZMod 2)) = 1 := by
  unfold wt
  rw [Finset.card_eq_one]
  refine ⟨q, ?_⟩
  ext p
  by_cases h : p = q
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem prod_cycle_not_boundary {X Y : BasedComplex} (i j k : ℤ) (hk : i + j = k)
    (u α : X.Cell → ZMod 2) (v β : Y.Cell → ZMod 2) (hu : X.IsCycle i u)
    (hα : X.IsCocycle i α) (huα : α ⬝ᵥ u ≠ 0)
    (hv : Y.IsCycle j v) (hβ : Y.IsCocycle j β) (hvβ : β ⬝ᵥ v ≠ 0) :
    (tensor X Y).IsCycle k (tensorVec u v) ∧
      ¬ (tensor X Y).IsBoundary k (tensorVec u v) := by
  subst hk
  have hcyc : (tensor X Y).IsCycle (i + j) (tensorVec u v) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨p, q⟩ h
      have h1 : u p ≠ 0 := left_ne_zero_of_mul h
      have h2 : v q ≠ 0 := right_ne_zero_of_mul h
      change X.deg p + Y.deg q = i + j
      rw [hu.1 p h1, hv.1 q h2]
    · funext pq
      obtain ⟨p, q⟩ := pq
      show (tensor X Y).bd.mulVec (tensorVec u v) (p, q) = 0
      rw [tensor_bd_mulVec]
      have e1 : (fun p' => tensorVec u v (p', q)) = fun p' => u p' * v q := rfl
      have e2 : (fun q' => tensorVec u v (p, q')) = fun q' => u p * v q' := rfl
      rw [e1, e2, mulVec_mul_const, mulVec_const_mul, hu.2, hv.2]
      simp
  refine ⟨hcyc, ?_⟩
  rintro ⟨W, -, hW⟩
  have hcoc : (tensor X Y).bd.transpose.mulVec (tensorVec α β) = 0 := by
    funext pq
    obtain ⟨p, q⟩ := pq
    show (tensor X Y).bd.transpose.mulVec (tensorVec α β) (p, q) = 0
    rw [tensor_bdT_mulVec]
    have e1 : (fun p' => tensorVec α β (p', q)) = fun p' => α p' * β q := rfl
    have e2 : (fun q' => tensorVec α β (p, q')) = fun q' => α p * β q' := rfl
    rw [e1, e2, mulVec_mul_const, mulVec_const_mul, hα.2, hβ.2]
    simp
  have h0 : tensorVec α β ⬝ᵥ tensorVec u v = 0 := by
    rw [hW, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hcoc, zero_dotProduct]
  have h1 : tensorVec α β ⬝ᵥ tensorVec u v = (α ⬝ᵥ u) * (β ⬝ᵥ v) := by
    simp only [dotProduct]
    rw [sum_tensor' (fun p => tensorVec α β p * tensorVec u v p), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [tensorVec]
    ring
  rw [h1] at h0
  exact mul_ne_zero huα hvβ h0

/-! ### Two-term complexes -/

lemma isTwoTerm_deg {C : BasedComplex} (hC : IsTwoTerm C) (q : C.Cell) :
    C.deg q = 1 ∨ C.deg q = 0 := by
  have := hC q
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this

lemma single_isChain {C : BasedComplex} (q : C.Cell) (i : ℤ) (hq : C.deg q = i) :
    C.IsChain i (Pi.single q 1) := by
  intro p hp
  by_cases h : p = q
  · rw [h]; exact hq
  · simp [Pi.single_apply, h] at hp

lemma single_isCycle_bot {C : BasedComplex} (hC : IsTwoTerm C) (q : C.Cell) (hq : C.deg q = 0) :
    C.IsCycle 0 (Pi.single q 1) := by
  refine ⟨single_isChain q 0 hq, ?_⟩
  rw [Matrix.mulVec_single_one]
  funext p
  simp only [Matrix.transpose_apply, Pi.zero_apply]
  by_contra h
  have := C.bd_deg p q h
  rcases isTwoTerm_deg hC p with h' | h' <;> omega

lemma single_isCocycle_top {C : BasedComplex} (hC : IsTwoTerm C) (q : C.Cell) (hq : C.deg q = 1) :
    C.IsCocycle 1 (Pi.single q 1) := by
  refine ⟨single_isChain q 1 hq, ?_⟩
  rw [Matrix.mulVec_single_one]
  funext p
  show C.bd q p = 0
  by_contra h
  have := C.bd_deg q p h
  rcases isTwoTerm_deg hC p with h' | h' <;> omega

lemma exists_ne_zero_of_ne {X : Type} {x : X → ZMod 2} (hx : x ≠ 0) : ∃ q, x q ≠ 0 := by
  by_contra h
  push Not at h
  exact hx (funext h)

/-- (Sys I) A nonzero `0`-cocycle of `C` and a nonzero `1`-cycle `r` of `D` give `d ≤ |r|`. -/
lemma E1 {C D : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D) (d : ℕ)
    (hd : (d : ℕ∞) ≤ (tensor C D).sysDist 1) (α : C.Cell → ZMod 2) (hα : C.IsCocycle 0 α)
    (hα0 : α ≠ 0) (r : D.Cell → ZMod 2) (hr : D.IsCycle 1 r) (hr0 : r ≠ 0) :
    (d : ℕ∞) ≤ wt r := by
  classical
  obtain ⟨q, hq⟩ := exists_ne_zero_of_ne hα0
  obtain ⟨j, hj⟩ := exists_ne_zero_of_ne hr0
  have hqdeg : C.deg q = 0 := hα.1 q hq
  have hjdeg : D.deg j = 1 := hr.1 j hj
  obtain ⟨hcyc, hnb⟩ := prod_cycle_not_boundary 0 1 1 (by norm_num) (Pi.single q 1) α r
    (Pi.single j 1) (single_isCycle_bot hC q hqdeg) hα
    (by rw [dotProduct_single, mul_one]; exact hq)
    hr (single_isCocycle_top hD j hjdeg) (by rw [single_dotProduct, one_mul]; exact hj)
  have h1 : (tensor C D).sysDist 1 ≤ wt (tensorVec (Pi.single q 1) r) :=
    iInf₂_le _ ⟨hcyc, hnb⟩
  rw [wt_tensorVec, wt_single, one_mul] at h1
  exact hd.trans h1

/-- (Sys II) A nonzero `0`-cocycle of `D` gives `d ≤ d_1(C)`. -/
lemma E2 {C D : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D) (d : ℕ)
    (hd : (d : ℕ∞) ≤ (tensor C D).sysDist 1) (β : D.Cell → ZMod 2) (hβ : D.IsCocycle 0 β)
    (hβ0 : β ≠ 0) : (d : ℕ∞) ≤ C.sysDist 1 := by
  classical
  refine le_iInf₂ fun x hx => ?_
  obtain ⟨hxc, hxnb⟩ := hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hxnb (zero_isBoundary C 1)
  obtain ⟨q, hq⟩ := exists_ne_zero_of_ne hx0
  obtain ⟨p, hp⟩ := exists_ne_zero_of_ne hβ0
  have hqdeg : C.deg q = 1 := hxc.1 q hq
  have hpdeg : D.deg p = 0 := hβ.1 p hp
  obtain ⟨hcyc, hnb⟩ := prod_cycle_not_boundary 1 0 1 (by norm_num) x (Pi.single q 1)
    (Pi.single p 1) β hxc (single_isCocycle_top hC q hqdeg)
    (by rw [single_dotProduct, one_mul]; exact hq)
    (single_isCycle_bot hD p hpdeg) hβ (by rw [dotProduct_single, mul_one]; exact hp)
  have h1 : (tensor C D).sysDist 1 ≤ wt (tensorVec x (Pi.single p 1)) :=
    iInf₂_le _ ⟨hcyc, hnb⟩
  rw [wt_tensorVec, wt_single, mul_one] at h1
  exact hd.trans h1

/-- (Cosys I) A nonzero `1`-cycle of `C` and a nonzero `0`-cocycle `r` of `D` give `d ≤ |r|`. -/
lemma E3 {C D : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D) (d : ℕ)
    (hd : (d : ℕ∞) ≤ (tensor (dual C) (dual D)).sysDist (-1)) (ξ : C.Cell → ZMod 2)
    (hξ : C.IsCycle 1 ξ) (hξ0 : ξ ≠ 0) (r : D.Cell → ZMod 2) (hr : D.IsCocycle 0 r)
    (hr0 : r ≠ 0) : (d : ℕ∞) ≤ wt r := by
  classical
  obtain ⟨q, hq⟩ := exists_ne_zero_of_ne hξ0
  obtain ⟨j, hj⟩ := exists_ne_zero_of_ne hr0
  have hqdeg : C.deg q = 1 := hξ.1 q hq
  have hjdeg : D.deg j = 0 := hr.1 j hj
  obtain ⟨hcyc, hnb⟩ := prod_cycle_not_boundary (X := dual C) (Y := dual D) (-1) 0 (-1)
    (by norm_num) (Pi.single q 1) ξ r (Pi.single j 1)
    ((dual_isCycle C (-1) _).2 (by rw [neg_neg]; exact single_isCocycle_top hC q hqdeg))
    ((dual_isCocycle C (-1) _).2 (by rw [neg_neg]; exact hξ))
    (by rw [dotProduct_single, mul_one]; exact hq)
    ((dual_isCycle D 0 _).2 (by rw [neg_zero]; exact hr))
    ((dual_isCocycle D 0 _).2 (by rw [neg_zero]; exact single_isCycle_bot hD j hjdeg))
    (by rw [single_dotProduct, one_mul]; exact hj)
  have h1 : (tensor (dual C) (dual D)).sysDist (-1) ≤ wt (tensorVec (Pi.single q 1) r) :=
    iInf₂_le _ ⟨hcyc, hnb⟩
  rw [wt_tensorVec, wt_single, one_mul] at h1
  exact hd.trans h1

/-- (Cosys II) A nonzero `1`-cycle of `D` gives `d ≤ d^0(C)`. -/
lemma E4 {C D : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D) (d : ℕ)
    (hd : (d : ℕ∞) ≤ (tensor (dual C) (dual D)).sysDist (-1)) (β : D.Cell → ZMod 2)
    (hβ : D.IsCycle 1 β) (hβ0 : β ≠ 0) : (d : ℕ∞) ≤ C.cosysDist 0 := by
  classical
  refine le_iInf₂ fun x hx => ?_
  obtain ⟨hxc, hxnb⟩ := hx
  have hx0 : x ≠ 0 := by rintro rfl; exact hxnb (zero_isCoboundary C 0)
  obtain ⟨q, hq⟩ := exists_ne_zero_of_ne hx0
  obtain ⟨p, hp⟩ := exists_ne_zero_of_ne hβ0
  have hqdeg : C.deg q = 0 := hxc.1 q hq
  have hpdeg : D.deg p = 1 := hβ.1 p hp
  obtain ⟨hcyc, hnb⟩ := prod_cycle_not_boundary (X := dual C) (Y := dual D) 0 (-1) (-1)
    (by norm_num) x (Pi.single q 1) (Pi.single p 1) β
    ((dual_isCycle C 0 _).2 (by rw [neg_zero]; exact hxc))
    ((dual_isCocycle C 0 _).2 (by rw [neg_zero]; exact single_isCycle_bot hC q hqdeg))
    (by rw [single_dotProduct, one_mul]; exact hq)
    ((dual_isCycle D (-1) _).2 (by rw [neg_neg]; exact single_isCocycle_top hD p hpdeg))
    ((dual_isCocycle D (-1) _).2 (by rw [neg_neg]; exact hβ))
    (by rw [dotProduct_single, mul_one]; exact hp)
  have h1 : (tensor (dual C) (dual D)).sysDist (-1) ≤ wt (tensorVec x (Pi.single p 1)) :=
    iInf₂_le _ ⟨hcyc, hnb⟩
  rw [wt_tensorVec, wt_single, mul_one] at h1
  exact hd.trans h1


/-! ### The Künneth-type lower bound for `A ⊗ B`, `B` concentrated in two adjacent degrees -/

section Core

variable {A B : BasedComplex}

lemma tcol_chain {k j : ℤ} {z : (tensor A B).Cell → ZMod 2} (hz : (tensor A B).IsChain k z)
    {b : B.Cell} (hb : B.deg b = j) : A.IsChain (k - j) (fun a => z (a, b)) := by
  intro a ha
  have := hz (a, b) ha
  change A.deg a + B.deg b = k at this
  omega

lemma bd_top {m : ℤ} (hB : ∀ b, B.deg b = m ∨ B.deg b = m + 1) {b : B.Cell}
    (hb : B.deg b = m + 1) (b' : B.Cell) : B.bd b b' = 0 := by
  by_contra h
  have := B.bd_deg b b' h
  rcases hB b' with h' | h' <;> omega

lemma bd_deg_of_ne {m : ℤ} (hB : ∀ b, B.deg b = m ∨ B.deg b = m + 1) {b b' : B.Cell}
    (h : B.bd b b' ≠ 0) : B.deg b = m ∧ B.deg b' = m + 1 := by
  have := B.bd_deg b b' h
  rcases hB b with h1 | h1 <;> rcases hB b' with h2 | h2 <;> constructor <;> omega

lemma cycle_B_part {z : (tensor A B).Cell → ZMod 2} (hz : (tensor A B).bd.mulVec z = 0)
    (a : A.Cell) (b : B.Cell) :
    B.bd.mulVec (fun v => z (a, v)) b = A.bd.mulVec (fun a' => z (a', b)) a := by
  have h := congrFun hz (a, b)
  rw [tensor_bd_mulVec] at h
  exact (zmod2_add_eq_zero _ _ h).symm

lemma col_top_cycle {m : ℤ} (hB : ∀ b, B.deg b = m ∨ B.deg b = m + 1)
    {z : (tensor A B).Cell → ZMod 2} (hz : (tensor A B).bd.mulVec z = 0) {b : B.Cell}
    (hb : B.deg b = m + 1) : A.bd.mulVec (fun a => z (a, b)) = 0 := by
  funext a
  rw [← cycle_B_part hz a b]
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  exact Finset.sum_eq_zero fun v _ => by rw [bd_top hB hb v, zero_mul]

lemma mulVec_contr (X : BasedComplex) {β : Type} [Fintype β] (c : β → ZMod 2)
    (w : β → X.Cell → ZMod 2) :
    X.bd.mulVec (fun a => ∑ b, c b * w b a) = fun a' => ∑ b, c b * X.bd.mulVec (w b) a' := by
  funext a'
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The core lemma: a nontrivial `k`-cycle of `A ⊗ B` either has a family of nontrivial
`(k-m-1)`-cycle columns indexed by the support of a nonzero `(m+1)`-cycle of `B`, or contracts
with an `m`-cocycle of `B` to a nontrivial `(k-m)`-cycle of `A`. -/
theorem core {m : ℤ} (hB : ∀ b, B.deg b = m ∨ B.deg b = m + 1) (k : ℤ)
    (z : (tensor A B).Cell → ZMod 2) (hz : (tensor A B).IsCycle k z)
    (hnb : ¬ (tensor A B).IsBoundary k z) :
    (∃ r : B.Cell → ZMod 2, r ≠ 0 ∧ B.IsCycle (m + 1) r ∧
        ∀ b, r b ≠ 0 → A.IsCycle (k - m - 1) (fun a => z (a, b)) ∧
          ¬ A.IsBoundary (k - m - 1) (fun a => z (a, b))) ∨
      (∃ β : B.Cell → ZMod 2, B.IsCocycle m β ∧
        A.IsCycle (k - m) (fun a => ∑ b, β b * z (a, b)) ∧
        ¬ A.IsBoundary (k - m) (fun a => ∑ b, β b * z (a, b))) := by
  classical
  obtain ⟨hzch, hzcyc⟩ := hz
  have colch : ∀ b, A.IsChain (k - B.deg b) (fun a => z (a, b)) := fun b => tcol_chain hzch rfl
  by_cases hA : ∃ b0, B.deg b0 = m + 1 ∧ ¬ A.IsBoundary (k - m - 1) (fun a => z (a, b0))
  · left
    obtain ⟨b0, hb0, hnb0⟩ := hA
    have hch0 : A.IsChain (k - m - 1) (fun a => z (a, b0)) :=
      isChain_congr (by rw [hb0]; ring) (colch b0)
    obtain ⟨α, hα, hαz⟩ := exists_cocycle_pairing A _ _ hch0 hnb0
    set r : B.Cell → ZMod 2 := fun b => α ⬝ᵥ (fun a => z (a, b)) with hr
    have hrsupp : ∀ b, r b ≠ 0 → B.deg b = m + 1 := by
      intro b hb
      rcases hB b with h | h
      · exfalso
        apply hb
        simp only [hr, dotProduct]
        refine Finset.sum_eq_zero fun a _ => ?_
        by_cases ha : α a = 0
        · rw [ha, zero_mul]
        · by_cases hz' : z (a, b) = 0
          · rw [hz', mul_zero]
          · exfalso
            have h1 := hα.1 a ha
            have h2 := colch b a hz'
            rw [h] at h2
            omega
      · exact h
    refine ⟨r, ?_, ⟨fun b hb => hrsupp b hb, ?_⟩, ?_⟩
    · intro h0
      exact hαz (congrFun h0 b0)
    · funext b'
      have key : ∀ a, (∑ b, B.bd b' b * z (a, b)) = A.bd.mulVec (fun a' => z (a', b')) a := by
        intro a
        have := cycle_B_part hzcyc a b'
        simpa only [Matrix.mulVec, dotProduct] using this
      have hpair : ∑ a, α a * A.bd.mulVec (fun a' => z (a', b')) a = 0 := by
        have := Matrix.dotProduct_mulVec α A.bd (fun a' => z (a', b'))
        rw [← Matrix.mulVec_transpose, hα.2, zero_dotProduct] at this
        simpa only [dotProduct] using this
      show ∑ b, B.bd b' b * r b = 0
      simp only [hr, dotProduct]
      calc ∑ b, B.bd b' b * ∑ a, α a * z (a, b)
          = ∑ a, α a * ∑ b, B.bd b' b * z (a, b) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            ring
        _ = ∑ a, α a * A.bd.mulVec (fun a' => z (a', b')) a := by simp only [key]
        _ = 0 := hpair
    · intro b hb
      have hbdeg := hrsupp b hb
      refine ⟨⟨isChain_congr (by rw [hbdeg]; ring) (colch b), col_top_cycle hB hzcyc hbdeg⟩, ?_⟩
      intro hbd
      exact hb (cocycle_dot_boundary hα hbd)
  · right
    push Not at hA
    have hv : ∀ b, ∃ v : A.Cell → ZMod 2, B.deg b = m + 1 →
        A.IsChain (k - m) v ∧ (fun a => z (a, b)) = A.bd.mulVec v := by
      intro b
      by_cases hb : B.deg b = m + 1
      · obtain ⟨v, hv1, hv2⟩ := hA b hb
        exact ⟨v, fun _ => ⟨isChain_congr (by ring) hv1, hv2⟩⟩
      · exact ⟨0, fun h => absurd h hb⟩
    choose v hv using hv
    set V : (tensor A B).Cell → ZMod 2 :=
      fun p => if B.deg p.2 = m + 1 then v p.2 p.1 else 0 with hV
    have hVch : (tensor A B).IsChain (k + 1) V := by
      rintro ⟨a, b⟩ hp
      by_cases hb : B.deg b = m + 1
      · have h1 : v b a ≠ 0 := by simpa [hV, hb] using hp
        have := (hv b hb).1 a h1
        change A.deg a + B.deg b = k + 1
        omega
      · exact absurd (by simp [hV, hb]) hp
    set z' := z + (tensor A B).bd.mulVec V with hz'
    have hz'ch : (tensor A B).IsChain k z' :=
      chain_add hzch (isChain_congr (by ring) (boundary_chain _ _ V hVch))
    have hz'cyc : (tensor A B).bd.mulVec z' = 0 := by
      rw [hz', Matrix.mulVec_add, hzcyc, bd_bd, add_zero]
    have hz'nb : ¬ (tensor A B).IsBoundary k z' := by
      rintro ⟨W, hW, hzW⟩
      apply hnb
      refine ⟨W + V, chain_add hW hVch, ?_⟩
      rw [Matrix.mulVec_add, ← hzW, hz', add_assoc, two_add_self, add_zero]
    have hz'top : ∀ a b, B.deg b = m + 1 → z' (a, b) = 0 := by
      intro a b hb
      have h1 : (tensor A B).bd.mulVec V (a, b) = z (a, b) := by
        rw [tensor_bd_mulVec]
        have e1 : (fun a' => V (a', b)) = v b := by funext a'; simp [hV, hb]
        have e2 : B.bd.mulVec (fun v' => V (a, v')) b = 0 := by
          simp only [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun v' _ => by rw [bd_top hB hb v', zero_mul]
        rw [e1, e2, add_zero, ← (hv b hb).2]
      show z (a, b) + (tensor A B).bd.mulVec V (a, b) = 0
      rw [h1]
      exact CharTwo.add_self_eq_zero _
    have hz'col : ∀ b, A.bd.mulVec (fun a => z' (a, b)) = 0 := by
      intro b
      rcases hB b with hb | hb
      · funext a
        rw [← cycle_B_part hz'cyc a b]
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        refine Finset.sum_eq_zero fun v' _ => ?_
        by_cases hbv : B.bd b v' = 0
        · rw [hbv, zero_mul]
        · rw [hz'top a v' (bd_deg_of_ne hB hbv).2, mul_zero]
      · have : (fun a => z' (a, b)) = 0 := funext fun a => hz'top a b hb
        rw [this, Matrix.mulVec_zero]
    have hcontr : ∀ β : B.Cell → ZMod 2, B.IsCocycle m β →
        (fun a => ∑ b, β b * z (a, b)) = (fun a => ∑ b, β b * z' (a, b)) := by
      intro β hβ
      funext a
      have hzero : ∑ b, β b * ((tensor A B).bd.mulVec V) (a, b) = 0 := by
        simp only [tensor_bd_mulVec, mul_add, Finset.sum_add_distrib]
        have t1 : ∀ b, β b * A.bd.mulVec (fun a' => V (a', b)) a = 0 := by
          intro b
          by_cases hβb : β b = 0
          · rw [hβb, zero_mul]
          · have hb : B.deg b = m := hβ.1 b hβb
            have hb' : ¬ B.deg b = m + 1 := by omega
            have : (fun a' => V (a', b)) = 0 := by funext a'; simp [hV, hb']
            rw [this, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
        rw [Finset.sum_eq_zero fun b _ => t1 b, zero_add]
        have := Matrix.dotProduct_mulVec β B.bd (fun v => V (a, v))
        rw [← Matrix.mulVec_transpose, hβ.2, zero_dotProduct] at this
        simpa only [dotProduct] using this
      show ∑ b, β b * z (a, b) = ∑ b, β b * (z (a, b) + (tensor A B).bd.mulVec V (a, b))
      simp only [mul_add, Finset.sum_add_distrib, hzero, add_zero]
    by_contra hcon
    apply hz'nb
    obtain ⟨Tm, hTm⟩ := exists_gen_inv B.bd
    set M : Matrix B.Cell B.Cell (ZMod 2) := 1 - B.bd * Tm with hM
    set βf : B.Cell → B.Cell → ZMod 2 := fun b'' b => if B.deg b = m then M b'' b else 0
      with hβf
    have hMB : M * B.bd = 0 := by
      rw [hM, Matrix.sub_mul, Matrix.one_mul, hTm, sub_self]
    have hβc : ∀ b'', B.IsCocycle m (βf b'') := by
      intro b''
      refine ⟨fun b hb => ?_, ?_⟩
      · by_contra h
        exact hb (by simp [hβf, h])
      · funext j
        have := congrFun (congrFun hMB b'') j
        simp only [Matrix.mul_apply, Matrix.zero_apply] at this
        show ∑ b, B.bd.transpose j b * βf b'' b = 0
        rw [← this]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.transpose_apply]
        by_cases hbj : B.bd b j = 0
        · simp [hbj]
        · have := (bd_deg_of_ne hB hbj).1
          simp [hβf, this, mul_comm]
    have hbd : ∀ b'', ∃ u : A.Cell → ZMod 2, B.deg b'' = m →
        A.IsChain (k - m + 1) u ∧ (fun a => ∑ b, βf b'' b * z' (a, b)) = A.bd.mulVec u := by
      intro b''
      by_cases hb'' : B.deg b'' = m
      · have hcyc : A.IsCycle (k - m) (fun a => ∑ b, βf b'' b * z' (a, b)) := by
          refine ⟨?_, ?_⟩
          · intro a ha
            obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
            have h1 : βf b'' b ≠ 0 := left_ne_zero_of_mul hb
            have h2 : z' (a, b) ≠ 0 := right_ne_zero_of_mul hb
            have hbm : B.deg b = m := (hβc b'').1 b h1
            have := hz'ch (a, b) h2
            change A.deg a + B.deg b = k at this
            omega
          · rw [mulVec_contr A (βf b'') (fun b a => z' (a, b))]
            funext a
            simp only [hz'col, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        by_cases hb : A.IsBoundary (k - m) (fun a => ∑ b, βf b'' b * z' (a, b))
        · obtain ⟨u, hu1, hu2⟩ := hb
          exact ⟨u, fun _ => ⟨hu1, hu2⟩⟩
        · exfalso
          apply hcon
          refine ⟨βf b'', hβc b'', ?_, ?_⟩
          · rw [hcontr _ (hβc b'')]; exact hcyc
          · rw [hcontr _ (hβc b'')]; exact hb
      · exact ⟨0, fun h => absurd h hb''⟩
    choose u hu using hbd
    set U : (tensor A B).Cell → ZMod 2 :=
      fun p => if B.deg p.2 = m then u p.2 p.1 else 0 with hU
    set V' : (tensor A B).Cell → ZMod 2 :=
      fun p => if B.deg p.2 = m + 1 then ∑ b, Tm p.2 b * z' (p.1, b) else 0 with hV'
    refine ⟨U + V', chain_add ?_ ?_, ?_⟩
    · rintro ⟨a, b⟩ hp
      by_cases hb : B.deg b = m
      · have h1 : u b a ≠ 0 := by simpa [hU, hb] using hp
        have := (hu b hb).1 a h1
        change A.deg a + B.deg b = k + 1
        omega
      · exact absurd (by simp [hU, hb]) hp
    · rintro ⟨a, b⟩ hp
      by_cases hb : B.deg b = m + 1
      · have h1 : ∑ b', Tm b b' * z' (a, b') ≠ 0 := by simpa [hV', hb] using hp
        obtain ⟨b', _, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
        have h2 : z' (a, b') ≠ 0 := right_ne_zero_of_mul hb'
        have h3 := hz'ch (a, b') h2
        change A.deg a + B.deg b' = k at h3
        have h4 : B.deg b' = m := by
          rcases hB b' with h | h
          · exact h
          · exact absurd (hz'top a b' h) h2
        change A.deg a + B.deg b = k + 1
        omega
      · exact absurd (by simp [hV', hb]) hp
    · funext p
      obtain ⟨a, b''⟩ := p
      show z' (a, b'') = (tensor A B).bd.mulVec (U + V') (a, b'')
      rw [Matrix.mulVec_add]
      show z' (a, b'') = (tensor A B).bd.mulVec U (a, b'') + (tensor A B).bd.mulVec V' (a, b'')
      rw [tensor_bd_mulVec, tensor_bd_mulVec]
      have t2 : B.bd.mulVec (fun v => U (a, v)) b'' = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : B.bd b'' j = 0
        · rw [hj, zero_mul]
        · have := (bd_deg_of_ne hB hj).2
          have hjm : ¬ B.deg j = m := by omega
          simp [hU, hjm]
      have t3 : A.bd.mulVec (fun a' => V' (a', b'')) a = 0 := by
        by_cases hb : B.deg b'' = m + 1
        · have e : (fun a' => V' (a', b'')) = fun a' => ∑ b, Tm b'' b * z' (a', b) := by
            funext a'; simp [hV', hb]
          rw [e, mulVec_contr A (Tm b'') (fun b a => z' (a, b))]
          simp only [hz'col, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
        · have e : (fun a' => V' (a', b'')) = 0 := by funext a'; simp [hV', hb]
          rw [e, Matrix.mulVec_zero, Pi.zero_apply]
      have t4 : B.bd.mulVec (fun v => V' (a, v)) b'' =
          ∑ b, (B.bd * Tm) b'' b * z' (a, b) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm (f := fun b j => B.bd b'' j * Tm j b * z' (a, b))]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : B.bd b'' j = 0
        · simp [hj]
        · have hj1 := (bd_deg_of_ne hB hj).2
          simp only [hV', if_pos hj1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          ring
      rw [t2, t3, t4, add_zero, zero_add]
      rcases hB b'' with hb | hb
      · have e : (fun a' => U (a', b'')) = u b'' := by funext a'; simp [hU, hb]
        rw [e, ← (hu b'' hb).2, ← Finset.sum_add_distrib]
        have hterm : ∀ b, βf b'' b * z' (a, b) + (B.bd * Tm) b'' b * z' (a, b) =
            (1 : Matrix B.Cell B.Cell (ZMod 2)) b'' b * z' (a, b) := by
          intro b
          rcases hB b with hbm | hbm
          · simp only [hβf, if_pos hbm, hM, ← add_mul, Matrix.sub_apply, sub_add_cancel]
          · rw [hz'top a b hbm]; simp
        simp only [hterm, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
      · have hbm : ¬ B.deg b'' = m := by omega
        have e : (fun a' => U (a', b'')) = 0 := by
          funext a'; simp [hU, hbm]
        rw [e, Matrix.mulVec_zero, Pi.zero_apply, zero_add, hz'top a b'' hb]
        symm
        refine Finset.sum_eq_zero fun b _ => ?_
        simp only [Matrix.mul_apply]
        rw [Finset.sum_eq_zero fun j _ => by rw [bd_top hB hb j, zero_mul], zero_mul]

lemma wt_le_of_cols (z : (tensor A B).Cell → ZMod 2) (r : B.Cell → ZMod 2)
    (h : ∀ b, r b ≠ 0 → ∃ a, z (a, b) ≠ 0) : wt r ≤ wt z := by
  classical
  unfold wt
  calc (Finset.univ.filter fun b => r b ≠ 0).card
      ≤ ((Finset.univ.filter fun p => z p ≠ 0).image
          (fun p : (tensor A B).Cell => (show A.Cell × B.Cell from p).2)).card := by
        refine Finset.card_le_card fun b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        obtain ⟨a, ha⟩ := h b hb
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(a, b), ha, rfl⟩
    _ ≤ _ := Finset.card_image_le

lemma wt_contr_le (β : B.Cell → ZMod 2) (z : (tensor A B).Cell → ZMod 2) :
    wt (fun a => ∑ b, β b * z (a, b)) ≤ wt z := by
  classical
  unfold wt
  calc (Finset.univ.filter fun a => (∑ b, β b * z (a, b)) ≠ 0).card
      ≤ ((Finset.univ.filter fun p => z p ≠ 0).image
          (fun p : (tensor A B).Cell => (show A.Cell × B.Cell from p).1)).card := by
        refine Finset.card_le_card fun a ha => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(a, b), right_ne_zero_of_mul hb, rfl⟩
    _ ≤ _ := Finset.card_image_le

/-- The distance bound for `A ⊗ B`, in terms of the two alternatives of the core lemma. -/
theorem main_sys {m : ℤ} (hB : ∀ b, B.deg b = m ∨ B.deg b = m + 1) (k k1 k2 k3 : ℤ)
    (hk1 : k1 = k - m) (hk2 : k2 = k - m - 1) (hk3 : k3 = m + 1) (d : ℕ)
    (hA1 : (∃ β : B.Cell → ZMod 2, β ≠ 0 ∧ B.IsCocycle m β) →
      ∀ x, A.IsCycle k1 x → ¬ A.IsBoundary k1 x → (d : ℕ∞) ≤ wt x)
    (hA2 : ∀ y, A.IsCycle k2 y → ¬ A.IsBoundary k2 y →
      ∀ r : B.Cell → ZMod 2, r ≠ 0 → B.IsCycle k3 r → (d : ℕ∞) ≤ wt r) :
    (d : ℕ∞) ≤ (tensor A B).sysDist k := by
  subst hk1 hk2 hk3
  refine le_iInf₂ fun z hz => ?_
  obtain ⟨hzc, hznb⟩ := hz
  rcases core hB k z hzc hznb with ⟨r, hr0, hrc, hcols⟩ | ⟨β, hβ, hxc, hxnb⟩
  · obtain ⟨b0, hb0⟩ := exists_ne_zero_of_ne hr0
    have h1 := hA2 _ (hcols b0 hb0).1 (hcols b0 hb0).2 r hr0 hrc
    refine h1.trans ?_
    have := wt_le_of_cols z r (fun b hb => by
      by_contra h
      push Not at h
      apply (hcols b hb).2
      have e : (fun a => z (a, b)) = 0 := funext h
      rw [e]
      exact zero_isBoundary A _)
    exact_mod_cast this
  · have hβ0 : β ≠ 0 := by
      rintro rfl
      apply hxnb
      have e : (fun a => ∑ b, (0 : B.Cell → ZMod 2) b * z (a, b)) = 0 := by
        funext a; simp
      rw [e]
      exact zero_isBoundary A _
    have h1 := hA1 ⟨β, hβ0, hβ⟩ _ hxc hxnb
    refine h1.trans ?_
    exact_mod_cast wt_contr_le β z

end Core


/-! ### The two distance bounds for the compacted code -/

section Final

variable {C D : BasedComplex}

theorem sys_part (hC : IsTwoTerm C) (hD : IsTwoTerm D) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (w : ℕ) (hg : ∀ i, IsMeasurementGadget (g i) (c i) w)
    (d : ℕ) (hd1 : (d : ℕ∞) ≤ (tensor C D).sysDist 1) :
    (d : ℕ∞) ≤ (tensor (cone (sumMap g)) D).sysDist 1 := by
  have hG : ∀ i, IsThreeTerm (G i) := fun i => (hg i).1
  have h1 : ∀ i, CheegerAtLeastOne (G i) := fun i => (hg i).2.1
  have h2 : ∀ i, GadgetCond2 (G i) := fun i => (hg i).2.2.1
  have h3 : ∀ i, GadgetCond3 (g i) (c i) := fun i => (hg i).2.2.2.1
  have hsp : ∀ i, BlockSparse (g i).mat 1 1 1 := fun i => (hg i).2.2.2.2.2.2.2
  obtain ⟨⟨hS0, hK0⟩, -⟩ := proposition_2 hC c hc hli g hG h2 h3
  have hDdeg : ∀ b, D.deg b = 0 ∨ D.deg b = 0 + 1 := by
    intro b
    rcases isTwoTerm_deg hD b with h | h
    · right; rw [h]; norm_num
    · left; exact h
  refine main_sys hDdeg 1 1 0 1 (by norm_num) (by norm_num) (by norm_num) d ?_ ?_
  · rintro ⟨β, hβ0, hβ⟩ x hx hxnb
    have hdC := E2 hC hD d hd1 β hβ hβ0
    have := (proposition_4 hC c hc hli g hG h1 h2 h3 hsp).2 d hdC
    exact this.trans (iInf₂_le x ⟨hx, hxnb⟩)
  · intro y hy hynb r hr0 hr
    obtain ⟨x, hx, hxb⟩ := hS0 y hy
    have hxnb : ¬ C.IsBoundary 0 x := by
      intro hb
      apply hynb
      have hix := (hK0 x hx).2 hb
      have e : y = (y + inclVec (sumMap g) x) + inclVec (sumMap g) x := by
        rw [add_assoc, two_add_self, add_zero]
      rw [e]
      exact isBoundary_add hxb hix
    obtain ⟨α, hα, hαx⟩ := exists_cocycle_pairing C 0 x hx.1 hxnb
    have hα0 : α ≠ 0 := by
      rintro rfl
      exact hαx (zero_dotProduct _)
    exact E1 hC hD d hd1 α hα hα0 r hr hr0

theorem cosys_part (hC : IsTwoTerm C) (hD : IsTwoTerm D) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (w : ℕ) (hg : ∀ i, IsMeasurementGadget (g i) (c i) w)
    (d : ℕ) (hd2 : (d : ℕ∞) ≤ (tensor C D).cosysDist 1) :
    (d : ℕ∞) ≤ (tensor (dual (cone (sumMap g))) (dual D)).sysDist (-1) := by
  have hG : ∀ i, IsThreeTerm (G i) := fun i => (hg i).1
  have h2 : ∀ i, GadgetCond2 (G i) := fun i => (hg i).2.2.1
  have h3 : ∀ i, GadgetCond3 (g i) (c i) := fun i => (hg i).2.2.2.1
  have hd2' : (d : ℕ∞) ≤ (tensor (dual C) (dual D)).sysDist (-1) := by
    rw [cosysDist_eq] at hd2
    exact hd2.trans (sysDist_le_of_iso (BasedIso.symm' (dualTensorIso C D)) (-1))
  obtain ⟨-, ⟨hS1, -⟩⟩ := proposition_2 hC c hc hli g hG h2 h3
  have hDdeg : ∀ b, (dual D).deg b = -1 ∨ (dual D).deg b = -1 + 1 := by
    intro b
    rcases isTwoTerm_deg hD b with h | h
    · left; change -D.deg b = -1; rw [h]
    · right; change -D.deg b = -1 + 1; rw [h]; norm_num
  refine main_sys hDdeg (-1) 0 (-1) 0 (by norm_num) (by norm_num) (by norm_num) d ?_ ?_
  · rintro ⟨β, hβ0, hβ⟩ x hx hxnb
    rw [dual_isCocycle, neg_neg] at hβ
    have hdC := E4 hC hD d hd2' β hβ hβ0
    have := proposition_3 hC g hG h2 d hdC
    rw [dual_isCycle, neg_zero] at hx
    rw [dual_isBoundary, neg_zero] at hxnb
    exact this.trans (iInf₂_le x ⟨hx, hxnb⟩)
  · intro y hy hynb r hr0 hr
    rw [dual_isCycle, neg_neg] at hy
    rw [dual_isBoundary, neg_neg] at hynb
    rw [dual_isCycle, neg_zero] at hr
    obtain ⟨ξ, hξ, hyξ⟩ := exists_cycle_pairing (cone (sumMap g)) 1 y hy.1 hynb
    have hξnb : ¬ (cone (sumMap g)).IsBoundary 1 ξ := by
      intro hb
      exact hyξ (cocycle_dot_boundary (X := cone (sumMap g)) hy hb)
    obtain ⟨x, hx, hxb⟩ := hS1 ξ hξ
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hξnb
      have e : inclVec (sumMap g) (0 : C.Cell → ZMod 2) = 0 := by
        funext p; cases p <;> rfl
      rw [e, add_zero] at hxb
      exact hxb
    exact E3 hC hD d hd2' x hx hx0 r hr hr0

end Final

end Prop5Aux

open Prop5Aux in
/-- Proposition 5 (arXiv:2603.02157v1, p. 13): the compacted code `CC• = cone(Σ_i f′[i])` of
the lifted gadgets `f[i] = g[i] ⊗ id_D` has `d_1(CC•) ≥ d` and `d^1(CC•) ≥ d`. -/
theorem solution {C D : BasedComplex} (hC : IsTwoTerm C) (hD : IsTwoTerm D) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (w : ℕ) (hg : ∀ i, IsMeasurementGadget (g i) (c i) w)
    (d : ℕ) (hd1 : (d : ℕ∞) ≤ (tensor C D).sysDist 1)
    (hd2 : (d : ℕ∞) ≤ (tensor C D).cosysDist 1) :
    FastSurgeryCond1 (fun i => (g i).tensorId D) d := by
  obtain ⟨φ5, -, -⟩ := lemma_5 (sumMap g) D
  refine ⟨?_, ?_⟩
  · calc (d : ℕ∞) ≤ (tensor (cone (sumMap g)) D).sysDist 1 :=
          sys_part hC hD c hc hli g w hg d hd1
      _ ≤ (cone ((sumMap g).tensorId D)).sysDist 1 := sysDist_le_of_iso φ5 1
      _ ≤ (compactedCode fun i => (g i).tensorId D).sysDist 1 :=
          sysDist_le_of_iso (isoCC (D := D) g) 1
  · calc (d : ℕ∞) ≤ (tensor (dual (cone (sumMap g))) (dual D)).sysDist (-1) :=
          cosys_part hC hD c hc hli g w hg d hd2
      _ ≤ (dual (tensor (cone (sumMap g)) D)).sysDist (-1) :=
          sysDist_le_of_iso (dualTensorIso _ _) _
      _ = (tensor (cone (sumMap g)) D).cosysDist 1 := (cosysDist_eq _ 1).symm
      _ ≤ (cone ((sumMap g).tensorId D)).cosysDist 1 := cosysDist_le_of_iso φ5 1
      _ ≤ (compactedCode fun i => (g i).tensorId D).cosysDist 1 :=
          cosysDist_le_of_iso (isoCC (D := D) g) 1
