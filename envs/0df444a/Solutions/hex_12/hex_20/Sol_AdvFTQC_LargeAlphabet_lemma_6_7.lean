-- Prove2me | solution 1 for AdvFTQC.LargeAlphabet.lemma_6_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:01:08.799359+00:00
-- url     : https://prove2.me/submissions/54dbbc0d-f87e-4d07-b4c0-8fd889d68722

import Mathlib
import Definitions.hex_bf.hex_00.Def_AdvFTQC_LargeAlphabet_SuitableFamily
import Theorems.hex_51.hex_b3.Thm_AdvFTQC_Codes_theorem_4_2

open scoped BigOperators Matrix ENNReal
open Polynomial
set_option linter.unusedSectionVars false

namespace L67

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- transport of a code along a coordinate equivalence `e : N ≃ M` -/
def trS {N M : Type} (e : N ≃ M) (W : Submodule F (M → F)) : Submodule F (N → F) :=
  W.comap (LinearMap.funLeft F F e.symm)

theorem mem_trS {N M : Type} (e : N ≃ M) (W : Submodule F (M → F)) (v : N → F) :
    v ∈ trS e W ↔ v ∘ e.symm ∈ W := Iff.rfl

theorem comp_mem_trS {N M : Type} (e : N ≃ M) (W : Submodule F (M → F)) (w : M → F)
    (hw : w ∈ W) : w ∘ e ∈ trS e W := by
  rw [mem_trS]
  have : (w ∘ e) ∘ e.symm = w := by funext m; simp
  rw [this]; exact hw

theorem trS_sup {N M : Type} (e : N ≃ M) (W₁ W₂ : Submodule F (M → F)) :
    trS e (W₁ ⊔ W₂) = trS e W₁ ⊔ trS e W₂ := by
  unfold trS
  have h : ∀ W : Submodule F (M → F), W.comap (LinearMap.funLeft F F e.symm) =
      W.map (LinearMap.funLeft F F e) := by
    intro W
    ext v
    simp only [Submodule.mem_comap, Submodule.mem_map]
    constructor
    · intro hv
      refine ⟨v ∘ e.symm, hv, ?_⟩
      funext n; simp [LinearMap.funLeft]
    · rintro ⟨w, hw, rfl⟩
      have : (LinearMap.funLeft F F e.symm) ((LinearMap.funLeft F F e) w) = w := by
        funext m; simp [LinearMap.funLeft]
      rw [this]; exact hw
  rw [h, h, h, Submodule.map_sup]

theorem trS_mono {N M : Type} (e : N ≃ M) {W₁ W₂ : Submodule F (M → F)} (h : W₁ ≤ W₂) :
    trS e W₁ ≤ trS e W₂ := Submodule.comap_mono h

theorem trS_le_iff {N M : Type} (e : N ≃ M) (W₁ W₂ : Submodule F (M → F)) :
    trS e W₁ ≤ trS e W₂ ↔ W₁ ≤ W₂ := by
  constructor
  · intro h w hw
    have := h (comp_mem_trS e W₁ w hw)
    rw [mem_trS] at this
    have h2 : (w ∘ e) ∘ e.symm = w := by funext m; simp
    rwa [h2] at this
  · exact trS_mono e

theorem trS_inj {N M : Type} (e : N ≃ M) {W₁ W₂ : Submodule F (M → F)} :
    trS e W₁ = trS e W₂ ↔ W₁ = W₂ := by
  constructor
  · intro h
    exact le_antisymm ((trS_le_iff e _ _).1 h.le) ((trS_le_iff e _ _).1 h.ge)
  · intro h; rw [h]

theorem dual_trS {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (e : N ≃ M) (W : Submodule F (M → F)) :
    AdvFTQC.LargeAlphabet.dual (trS e W) = trS e (AdvFTQC.Codes.dual W) := by
  ext v
  constructor
  · intro hv
    show v ∘ e.symm ∈ AdvFTQC.Codes.dual W
    intro c hc
    rw [comp_equiv_symm_dotProduct]
    exact hv _ (comp_mem_trS e W c hc)
  · intro hv c hc
    have h1 : (v ∘ e.symm) ⬝ᵥ (c ∘ e.symm) = 0 := hv _ hc
    rw [comp_equiv_symm_dotProduct] at h1
    have h2 : (c ∘ e.symm) ∘ e = c := by funext n; simp
    rwa [h2] at h1

theorem hammingNorm_comp {N M : Type} [Fintype N] [Fintype M] (e : N ≃ M) (w : M → F) :
    hammingNorm (w ∘ e) = hammingNorm w := by
  classical
  unfold hammingNorm
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext m
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding, Function.comp_apply]
  constructor
  · rintro ⟨n, hn, rfl⟩; exact hn
  · intro hm; exact ⟨e.symm m, by simpa using hm, by simp⟩

/-- double dual in the `Codes` namespace -/
theorem cdual_le_dual_dual {N : Type} [Fintype N] (W : Submodule F (N → F)) :
    W ≤ AdvFTQC.Codes.dual (AdvFTQC.Codes.dual W) := by
  intro w hw c hc
  rw [dotProduct_comm]
  exact hc w hw

theorem cfinrank_dual {N : Type} [Fintype N] (C : Submodule F (N → F)) :
    Module.finrank F (AdvFTQC.Codes.dual C) = Fintype.card N - Module.finrank F C := by
  classical
  have hB : (Matrix.toBilin' (1 : Matrix N N F)).Nondegenerate :=
    (Matrix.nondegenerate_toBilin'_iff).2 (Matrix.nondegenerate_of_det_ne_zero (by simp))
  have h : AdvFTQC.Codes.dual C = (Matrix.toBilin' (1 : Matrix N N F)).orthogonal C := by
    ext x
    simp only [LinearMap.BilinForm.mem_orthogonal_iff,
      Matrix.toBilin'_apply', Matrix.one_mulVec]
    constructor
    · intro hx c hc; rw [dotProduct_comm]; exact hx c hc
    · intro hx c hc; rw [dotProduct_comm]; exact hx c hc
  rw [h, LinearMap.BilinForm.finrank_orthogonal hB, Module.finrank_fintype_fun_eq_card]

theorem cdual_dual {N : Type} [Fintype N] (W : Submodule F (N → F)) :
    AdvFTQC.Codes.dual (AdvFTQC.Codes.dual W) = W := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (cdual_le_dual_dual W)
  rw [cfinrank_dual, cfinrank_dual]
  have : Module.finrank F W ≤ Fintype.card N := by
    have := Submodule.finrank_le W
    rwa [Module.finrank_fintype_fun_eq_card] at this
  omega

theorem cdual_anti {N : Type} [Fintype N] {W₁ W₂ : Submodule F (N → F)} (h : W₁ ≤ W₂) :
    AdvFTQC.Codes.dual W₂ ≤ AdvFTQC.Codes.dual W₁ := by
  intro v hv c hc
  exact hv c (h hc)

/-- transport of the X-distance -/
theorem distX_trS {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (e : N ≃ M) (CX CZ : Submodule F (M → F)) :
    AdvFTQC.LargeAlphabet.CSSCode.distX (⟨trS e CX, trS e CZ⟩ : AdvFTQC.LargeAlphabet.CSSCode F N) =
      AdvFTQC.Codes.CSSCode.xDistance (⟨CX, CZ⟩ : AdvFTQC.Codes.CSSCode F M) := by
  unfold AdvFTQC.LargeAlphabet.CSSCode.distX AdvFTQC.Codes.CSSCode.xDistance
  simp only
  rw [dual_trS, ← trS_sup]
  apply le_antisymm
  · refine le_iInf₂ fun c hc => le_iInf fun hc' => ?_
    have hmem : c ∘ e ∈ ((trS e (CX ⊔ AdvFTQC.Codes.dual CZ) : Submodule F (N → F)) : Set (N → F)) \
        ((trS e (AdvFTQC.Codes.dual CZ) : Submodule F (N → F)) : Set (N → F)) := by
      refine ⟨comp_mem_trS e _ c hc, fun h => hc' ?_⟩
      have h' := (mem_trS e _ _).1 h
      have h2 : (c ∘ e) ∘ e.symm = c := by funext m; simp
      rwa [h2] at h'
    refine (iInf₂_le (c ∘ e) hmem).trans ?_
    rw [hammingNorm_comp]
  · refine le_iInf₂ fun c hc => ?_
    have h1 : c ∘ e.symm ∈ CX ⊔ AdvFTQC.Codes.dual CZ := hc.1
    have h2 : c ∘ e.symm ∉ AdvFTQC.Codes.dual CZ := hc.2
    refine (iInf₂_le (c ∘ e.symm) h1).trans ((iInf_le _ h2).trans ?_)
    rw [hammingNorm_comp]

theorem distZ_trS {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (e : N ≃ M) (CX CZ : Submodule F (M → F)) :
    AdvFTQC.LargeAlphabet.CSSCode.distZ (⟨trS e CX, trS e CZ⟩ : AdvFTQC.LargeAlphabet.CSSCode F N) =
      AdvFTQC.Codes.CSSCode.zDistance (⟨CX, CZ⟩ : AdvFTQC.Codes.CSSCode F M) := by
  unfold AdvFTQC.LargeAlphabet.CSSCode.distZ AdvFTQC.Codes.CSSCode.zDistance
  simp only
  rw [dual_trS, ← trS_sup]
  apply le_antisymm
  · refine le_iInf₂ fun c hc => le_iInf fun hc' => ?_
    have hmem : c ∘ e ∈ ((trS e (CZ ⊔ AdvFTQC.Codes.dual CX) : Submodule F (N → F)) : Set (N → F)) \
        ((trS e (AdvFTQC.Codes.dual CX) : Submodule F (N → F)) : Set (N → F)) := by
      refine ⟨comp_mem_trS e _ c hc, fun h => hc' ?_⟩
      have h' := (mem_trS e _ _).1 h
      have h2 : (c ∘ e) ∘ e.symm = c := by funext m; simp
      rwa [h2] at h'
    refine (iInf₂_le (c ∘ e) hmem).trans ?_
    rw [hammingNorm_comp]
  · refine le_iInf₂ fun c hc => ?_
    have h1 : c ∘ e.symm ∈ CZ ⊔ AdvFTQC.Codes.dual CX := hc.1
    have h2 : c ∘ e.symm ∉ AdvFTQC.Codes.dual CX := hc.2
    refine (iInf₂_le (c ∘ e.symm) h1).trans ((iInf_le _ h2).trans ?_)
    rw [hammingNorm_comp]

theorem codeDistance_trS {N M : Type} [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (e : N ≃ M) (W : Submodule F (M → F)) :
    AdvFTQC.LargeAlphabet.codeDistance (trS e W) = AdvFTQC.Codes.codeDistance W := by
  unfold AdvFTQC.LargeAlphabet.codeDistance AdvFTQC.Codes.codeDistance
  apply le_antisymm
  · refine le_iInf₂ fun c hc => le_iInf fun hc' => ?_
    have h0 : c ∘ e ≠ 0 := by
      intro h; apply hc'; funext m
      have := congrFun h (e.symm m); simpa using this
    refine (iInf₂_le (c ∘ e) (comp_mem_trS e W c hc)).trans ((iInf_le _ h0).trans ?_)
    rw [hammingNorm_comp]
  · refine le_iInf₂ fun c hc => le_iInf fun hc' => ?_
    have h0 : c ∘ e.symm ≠ 0 := by
      intro h; apply hc'; funext m
      have := congrFun h (e m); simpa using this
    refine (iInf₂_le (c ∘ e.symm) hc).trans ((iInf_le _ h0).trans ?_)
    rw [hammingNorm_comp]


theorem trS_eq_map {N M : Type} (e : N ≃ M) (W : Submodule F (M → F)) :
    trS e W = W.map (LinearMap.funLeft F F e) := by
  ext v
  simp only [trS, Submodule.mem_comap, Submodule.mem_map]
  constructor
  · intro hv
    refine ⟨v ∘ e.symm, hv, ?_⟩
    funext n; simp [LinearMap.funLeft]
  · rintro ⟨w, hw, rfl⟩
    have : (LinearMap.funLeft F F e.symm) ((LinearMap.funLeft F F e) w) = w := by
      funext m; simp [LinearMap.funLeft]
    rw [this]; exact hw

/-- transport of tensor product codes -/
theorem tensorCode_trS {ι : Type} [Fintype ι] {N M : ι → Type} (e : ∀ j, N j ≃ M j)
    (W : ∀ j, Submodule F (M j → F)) :
    AdvFTQC.LargeAlphabet.tensorCode (fun j => trS (e j) (W j)) =
      trS (Equiv.piCongrRight e) (AdvFTQC.Codes.tensorCode W) := by
  rw [trS_eq_map, AdvFTQC.Codes.tensorCode, Submodule.map_span, AdvFTQC.LargeAlphabet.tensorCode]
  congr 1
  ext w
  simp only [Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨AdvFTQC.Codes.tensorVec (fun j => c j ∘ (e j).symm), ⟨fun j => c j ∘ (e j).symm,
      fun j => hc j, rfl⟩, ?_⟩
    funext x
    simp [AdvFTQC.Codes.tensorVec, LinearMap.funLeft, Equiv.piCongrRight]
  · rintro ⟨v, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun j => c j ∘ e j, fun j => comp_mem_trS (e j) (W j) (c j) (hc j), ?_⟩
    funext x
    simp [AdvFTQC.Codes.tensorVec, LinearMap.funLeft, Equiv.piCongrRight]

theorem span_orth {V : Type} [Fintype V] [DecidableEq V] (S T : Set (V → F))
    (h : ∀ s ∈ S, ∀ t ∈ T, s ⬝ᵥ t = 0) :
    Submodule.span F S ≤ AdvFTQC.LargeAlphabet.dual (Submodule.span F T) := by
  rw [Submodule.span_le]
  intro s hs c hc
  induction hc using Submodule.span_induction with
  | mem t ht => exact h s hs t ht
  | zero => simp
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]

/-- tensor products of pairwise orthogonal factors are orthogonal (nonempty index type) -/
theorem tensor_orth {ι : Type} [Fintype ι] [DecidableEq ι] (j₀ : ι) {N : ι → Type}
    [∀ j, Fintype (N j)] [∀ j, DecidableEq (N j)]
    (C D : ∀ j, Submodule F (N j → F)) (h : ∀ j, ∀ c ∈ C j, ∀ d ∈ D j, c ⬝ᵥ d = 0) :
    AdvFTQC.LargeAlphabet.tensorCode C ≤
      AdvFTQC.LargeAlphabet.dual (AdvFTQC.LargeAlphabet.tensorCode D) := by
  apply span_orth
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
  have : (fun v : (∀ j, N j) => ∏ i, c i (v i)) ⬝ᵥ (fun v => ∏ i, d i (v i)) =
      ∏ i, (c i ⬝ᵥ d i) := by
    simp only [dotProduct]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr ?_ fun x _ => ?_
    · simp [Fintype.piFinset_univ]
    · rw [← Finset.prod_mul_distrib]
  rw [this]
  exact Finset.prod_eq_zero (Finset.mem_univ j₀) (h j₀ _ (hc j₀) _ (hd j₀))

theorem distX_top {V : Type} [Fintype V] [DecidableEq V] (C : AdvFTQC.LargeAlphabet.CSSCode F V)
    (h : C.CX ≤ AdvFTQC.LargeAlphabet.dual C.CZ) : C.distX = ⊤ := by
  unfold AdvFTQC.LargeAlphabet.CSSCode.distX
  refine le_antisymm le_top (le_iInf₂ fun c hc => ?_)
  exact absurd ((sup_le h le_rfl) hc.1) hc.2

theorem distZ_top {V : Type} [Fintype V] [DecidableEq V] (C : AdvFTQC.LargeAlphabet.CSSCode F V)
    (h : C.CZ ≤ AdvFTQC.LargeAlphabet.dual C.CX) : C.distZ = ⊤ := by
  unfold AdvFTQC.LargeAlphabet.CSSCode.distZ
  refine le_antisymm le_top (le_iInf₂ fun c hc => ?_)
  exact absurd ((sup_le h le_rfl) hc.1) hc.2

/-! ### Reed–Solomon facts on a coordinate set `E ⊆ F` -/

/-- `β ∗ ev_E(F[X]_{<ℓ})` -/
noncomputable def ZC (E : Finset F) (ℓ : ℕ) (β : E → F) : Submodule F (E → F) :=
  AdvFTQC.Codes.weightCode β
    ((AdvFTQC.Codes.polySpace1 F (Set.Ico (0 : ℝ) (ℓ : ℝ))).map (AdvFTQC.Codes.evalOn1 F E))

/-- `β ∗ ev_E(F[X]_{<ℓ, A})` -/
noncomputable def XDC (A E : Finset F) (ℓ : ℕ) (β : E → F) : Submodule F (E → F) :=
  AdvFTQC.Codes.weightCode β
    ((AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (ℓ : ℝ)) (A : Set F)).map
      (AdvFTQC.Codes.evalOn1 F E))

theorem polySpace_eq (k : ℕ) :
    AdvFTQC.Codes.polySpace1 F (Set.Ico (0 : ℝ) (k : ℝ)) = Polynomial.degreeLT F k := by
  classical
  rw [AdvFTQC.Codes.polySpace1, Polynomial.degreeLT_eq_span_X_pow]
  congr 1
  ext p
  simp [Set.mem_Ico]

theorem mem_polyV (m : ℕ) (A : Finset F) (p : F[X]) :
    p ∈ AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F) ↔
      p ∈ Polynomial.degreeLT F m ∧ ∀ a ∈ A, p.eval a = 0 := by
  rw [AdvFTQC.Codes.polySpace1Vanishing, polySpace_eq, Submodule.mem_inf]
  simp [Submodule.mem_iInf, LinearMap.mem_ker]

theorem mem_ZC (E : Finset F) (ℓ : ℕ) (β : E → F) (v : E → F) :
    v ∈ ZC E ℓ β ↔ ∃ f ∈ Polynomial.degreeLT F ℓ, v = fun x => β x * f.eval (x : F) := by
  rw [ZC, AdvFTQC.Codes.weightCode, polySpace_eq]
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, ⟨f, hf, rfl⟩, rfl⟩

theorem mem_XDC (A E : Finset F) (ℓ : ℕ) (β : E → F) (v : E → F) :
    v ∈ XDC A E ℓ β ↔ ∃ f, (f ∈ Polynomial.degreeLT F ℓ ∧ ∀ a ∈ A, f.eval a = 0) ∧
      v = fun x => β x * f.eval (x : F) := by
  rw [XDC, AdvFTQC.Codes.weightCode]
  simp only [Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨f, (mem_polyV ℓ A f).1 hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨_, ⟨f, (mem_polyV ℓ A f).2 hf, rfl⟩, rfl⟩

theorem XDC_le_ZC (A E : Finset F) (ℓ : ℕ) (β : E → F) : XDC A E ℓ β ≤ ZC E ℓ β := by
  intro v hv
  obtain ⟨f, hf, rfl⟩ := (mem_XDC A E ℓ β v).1 hv
  exact (mem_ZC E ℓ β _).2 ⟨f, hf.1, rfl⟩

theorem XDC_empty (E : Finset F) (ℓ : ℕ) (β : E → F) : XDC ∅ E ℓ β = ZC E ℓ β := by
  apply le_antisymm (XDC_le_ZC _ _ _ _)
  intro v hv
  obtain ⟨f, hf, rfl⟩ := (mem_ZC E ℓ β v).1 hv
  exact (mem_XDC ∅ E ℓ β _).2 ⟨f, ⟨hf, by simp⟩, rfl⟩

/-- Reed–Solomon distance -/
theorem ZC_dist (E : Finset F) (ℓ : ℕ) (β : E → F) (hβ : ∀ x, β x ≠ 0) (v : E → F)
    (hv : v ∈ ZC E ℓ β) (h0 : v ≠ 0) : E.card + 1 ≤ hammingNorm v + ℓ := by
  classical
  obtain ⟨f, hf, rfl⟩ := (mem_ZC E ℓ β v).1 hv
  have hf0 : f ≠ 0 := by
    rintro rfl; apply h0; funext x; simp
  have hdeg : f.natDegree < ℓ := by
    rw [Polynomial.mem_degreeLT] at hf
    exact (Polynomial.natDegree_lt_iff_degree_lt hf0).2 hf
  set Z := (Finset.univ : Finset E).filter (fun x : E => f.eval (x : F) = 0) with hZ
  have hZcard : Z.card ≤ f.natDegree := by
    have h1 : Z.card ≤ f.roots.toFinset.card := by
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      apply Finset.card_le_card
      intro y hy
      simp only [Finset.mem_map, hZ, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coe_subtype] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0]
      exact hx
    exact h1.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f))
  have hsplit : Z.card + ((Finset.univ : Finset E).filter (fun x : E => ¬ f.eval (x : F) = 0)).card
      = E.card := by
    rw [hZ, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_coe]
  have hham : hammingNorm (fun x : E => β x * f.eval (x : F)) =
      ((Finset.univ : Finset E).filter (fun x : E => ¬ f.eval (x : F) = 0)).card := by
    unfold hammingNorm
    congr 1
    ext x
    simp [hβ x]
  rw [hham]
  omega

/-- distance of the dual of a shortened Reed–Solomon code -/
theorem dualXDC_dist (A E : Finset F) (hAE : Disjoint A E) (ℓ : ℕ) (β : E → F)
    (hβ : ∀ x, β x ≠ 0) (w : E → F) (hw : w ∈ AdvFTQC.Codes.dual (XDC A E ℓ β)) (h0 : w ≠ 0) :
    ℓ + 1 ≤ hammingNorm w + A.card := by
  classical
  by_contra hlt
  push Not at hlt
  set T := (Finset.univ : Finset E).filter (fun x : E => w x ≠ 0) with hT
  have hTc : hammingNorm w = T.card := rfl
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, w x₀ ≠ 0 := by
    by_contra hne; push Not at hne; exact h0 (funext hne)
  have hx₀T : x₀ ∈ T := by simp [hT, hx₀]
  set S : Finset F := (T.erase x₀).image Subtype.val ∪ A with hS
  have hScard : S.card ≤ T.card - 1 + A.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_image_le (s := T.erase x₀) (f := Subtype.val)
    rw [Finset.card_erase_of_mem hx₀T] at this
    omega
  set g : F[X] := Lagrange.nodal S id with hg
  have hgdeg : g ∈ Polynomial.degreeLT F ℓ := by
    rw [Polynomial.mem_degreeLT, hg, Lagrange.degree_nodal]
    have hTpos : 1 ≤ T.card := Finset.card_pos.2 ⟨x₀, hx₀T⟩
    exact_mod_cast (by omega : S.card < ℓ)
  have hgA : ∀ a ∈ A, g.eval a = 0 := by
    intro a ha
    have := Lagrange.eval_nodal_at_node (s := S) (v := (id : F → F))
      (Finset.mem_union_right _ ha)
    simpa [hg] using this
  have hmem : (fun x : E => β x * g.eval (x : F)) ∈ XDC A E ℓ β :=
    (mem_XDC A E ℓ β _).2 ⟨g, ⟨hgdeg, hgA⟩, rfl⟩
  have hdot := hw _ hmem
  rw [dotProduct, Finset.sum_eq_single x₀] at hdot
  · have hgx₀ : g.eval (x₀ : F) ≠ 0 := by
      rw [hg, Lagrange.eval_nodal]
      refine Finset.prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 ?_
      intro hy'
      simp only [id] at hy'
      rw [← hy'] at hy
      rcases Finset.mem_union.1 hy with h | h
      · obtain ⟨z, hz, hzx⟩ := Finset.mem_image.1 h
        have : z = x₀ := Subtype.ext hzx
        rw [this] at hz
        simp at hz
      · exact Finset.disjoint_left.1 hAE h x₀.2
    exact mul_ne_zero hx₀ (mul_ne_zero (hβ x₀) hgx₀) hdot
  · intro b _ hb
    by_cases hbT : w b = 0
    · rw [hbT, zero_mul]
    · have hbS : (b : F) ∈ S := by
        refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨b, ?_, rfl⟩)
        exact Finset.mem_erase.2 ⟨hb, by simp [hT, hbT]⟩
      have : g.eval (b : F) = 0 := by
        have := Lagrange.eval_nodal_at_node (s := S) (v := (id : F → F)) hbS
        simpa [hg] using this
      simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h


/-! ### CSS encodings -/

/-- a criterion for a CSS encoding map with empty gauge register -/
theorem isCSSEncoding_of {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]
    (D : AdvFTQC.LargeAlphabet.EncodedCode F V K Empty)
    (h0 : AdvFTQC.LargeAlphabet.dual D.CX ≤ D.CZ)
    (h1 : ∀ z, D.enc z ∈ D.CZ)
    (h2 : ∀ c ∈ D.CZ, ∃ x : K → F, c - D.enc (Sum.elim x 0) ∈ AdvFTQC.LargeAlphabet.dual D.CX)
    (h3 : ∀ z, D.enc z ∈ AdvFTQC.LargeAlphabet.dual D.CX → z = 0) :
    D.IsCSSEncoding := by
  have hstab : ∀ v, v ∈ D.stab ↔ v ∈ AdvFTQC.LargeAlphabet.dual D.CX := by
    intro v
    simp only [AdvFTQC.LargeAlphabet.EncodedCode.stab, Submodule.mem_inf]
    exact ⟨fun h => h.2, fun h => ⟨h0 h, h⟩⟩
  have hsup : D.CZ ⊔ AdvFTQC.LargeAlphabet.dual D.CX = D.CZ := sup_eq_left.2 h0
  have hencQ : ∀ z, D.encQ z = Submodule.Quotient.mk (D.enc z) := fun z => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z₁ z₂ h
    rw [hencQ, hencQ, Submodule.Quotient.eq, ← map_sub, hstab] at h
    exact sub_eq_zero.1 (h3 _ h)
  · rw [hsup]
    ext q
    simp only [LinearMap.mem_range, Submodule.mem_map, Submodule.mkQ_apply]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨D.enc z, h1 z, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨x, hx⟩ := h2 c hc
      refine ⟨Sum.elim x 0, ?_⟩
      rw [hencQ, Submodule.Quotient.eq, hstab]
      have := Submodule.neg_mem _ hx
      rwa [neg_sub] at this
  · ext q
    simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_map, Submodule.mkQ_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨D.enc (Sum.elim x 0), h1 _, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨x, hx⟩ := h2 c hc
      refine ⟨x, ?_⟩
      rw [hencQ, Submodule.Quotient.eq, hstab]
      have := Submodule.neg_mem _ hx
      rwa [neg_sub] at this
  · ext q
    simp only [Set.mem_range, SetLike.mem_coe, Submodule.mem_map, Submodule.mkQ_apply]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      have : (Sum.elim 0 y : K ⊕ Empty → F) = 0 := by
        funext s; cases s with
        | inl a => rfl
        | inr e => exact e.elim
      rw [this, hencQ, map_zero]
    · rintro ⟨s, hs, rfl⟩
      refine ⟨fun e => e.elim, ?_⟩
      have : (Sum.elim 0 (fun e => e.elim) : K ⊕ Empty → F) = 0 := by
        funext s; cases s with
        | inl a => rfl
        | inr e => exact e.elim
      rw [this, hencQ, map_zero, Submodule.Quotient.eq, zero_sub, Submodule.neg_mem_iff, hstab]
      exact hs

/-! ### the interpolation encoding of a factor code -/

/-- Lagrange interpolation at the nodes `aE j ∈ A` -/
noncomputable def interpL {k : ℕ} {A : Finset F} (aE : Fin k ≃ A) : (Fin k → F) →ₗ[F] F[X] :=
  Lagrange.interpolate Finset.univ (fun j => ((aE j : A) : F))

theorem interpL_injOn {k : ℕ} {A : Finset F} (aE : Fin k ≃ A) :
    Set.InjOn (fun j => ((aE j : A) : F)) (Finset.univ : Finset (Fin k)) := by
  intro i _ j _ h
  exact aE.injective (Subtype.ext h)

theorem interpL_eval {k : ℕ} {A : Finset F} (aE : Fin k ≃ A) (r : Fin k → F) (j : Fin k) :
    (interpL aE r).eval ((aE j : A) : F) = r j :=
  Lagrange.eval_interpolate_at_node r (interpL_injOn aE) (Finset.mem_univ j)

theorem interpL_deg {k : ℕ} {A : Finset F} (aE : Fin k ≃ A) (r : Fin k → F) :
    interpL aE r ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT]
  have := Lagrange.degree_interpolate_lt (s := (Finset.univ : Finset (Fin k)))
    (v := fun j => ((aE j : A) : F)) (r := r) (interpL_injOn aE)
  rw [Finset.card_univ, Fintype.card_fin] at this
  exact this

/-- the encoding `z ↦ β ∗ ev_E(interp(γ ∗ z))`, with coordinates relabelled by `eE` -/
noncomputable def encL {n k : ℕ} {A E : Finset F} (aE : Fin k ≃ A) (eE : Fin n ≃ E)
    (β : E → F) (γ : Fin k → F) : ((Fin k ⊕ Empty) → F) →ₗ[F] (Fin n → F) :=
  LinearMap.funLeft F F eE ∘ₗ AdvFTQC.Codes.hadamardMul β ∘ₗ AdvFTQC.Codes.evalOn1 F E ∘ₗ
    interpL aE ∘ₗ AdvFTQC.Codes.hadamardMul γ ∘ₗ LinearMap.funLeft F F Sum.inl

theorem encL_apply {n k : ℕ} {A E : Finset F} (aE : Fin k ≃ A) (eE : Fin n ≃ E)
    (β : E → F) (γ : Fin k → F) (z : (Fin k ⊕ Empty) → F) :
    encL aE eE β γ z = (fun x : E => β x *
      (interpL aE (fun j => γ j * z (Sum.inl j))).eval (x : F)) ∘ eE := rfl

/-- the factor code `(β ∗ ev_E(F[X]_{<ℓ,A}))^⊥, β ∗ ev_E(F[X]_{<ℓ})` with the interpolation
encoding, on the coordinates `Fin n` -/
noncomputable def facCode {n k : ℕ} (A E : Finset F) (aE : Fin k ≃ A) (eE : Fin n ≃ E) (ℓ : ℕ)
    (β : E → F) (γ : Fin k → F) : AdvFTQC.LargeAlphabet.EncodedCode F (Fin n) (Fin k) Empty where
  CX := trS eE (AdvFTQC.Codes.dual (XDC A E ℓ β))
  CZ := trS eE (ZC E ℓ β)
  enc := encL aE eE β γ

theorem facCode_dualCX {n k : ℕ} (A E : Finset F) (aE : Fin k ≃ A) (eE : Fin n ≃ E) (ℓ : ℕ)
    (β : E → F) (γ : Fin k → F) :
    AdvFTQC.LargeAlphabet.dual (facCode A E aE eE ℓ β γ).CX = trS eE (XDC A E ℓ β) := by
  show AdvFTQC.LargeAlphabet.dual (trS eE (AdvFTQC.Codes.dual (XDC A E ℓ β))) = _
  rw [dual_trS, cdual_dual]

theorem card_of_equiv {n : ℕ} {E : Finset F} (eE : Fin n ≃ E) : E.card = n := by
  have := Fintype.card_congr eE
  simpa using this.symm

theorem facCode_good {n k : ℕ} (A E : Finset F) (aE : Fin k ≃ A)
    (eE : Fin n ≃ E) (ℓ : ℕ) (hkℓ : k ≤ ℓ) (hℓn : ℓ ≤ n) (β : E → F) (hβ : ∀ x, β x ≠ 0)
    (γ : Fin k → F) (hγ : ∀ j, γ j ≠ 0) :
    (facCode A E aE eE ℓ β γ).toCSSCode.IsNonSubsystem ∧
      (facCode A E aE eE ℓ β γ).IsCSSEncoding := by
  have hEc := card_of_equiv eE
  have h0 : AdvFTQC.LargeAlphabet.dual (facCode A E aE eE ℓ β γ).CX ≤
      (facCode A E aE eE ℓ β γ).CZ := by
    rw [facCode_dualCX]
    exact trS_mono eE (XDC_le_ZC A E ℓ β)
  refine ⟨h0, isCSSEncoding_of _ h0 ?_ ?_ ?_⟩
  · -- the encoding lands in `C_Z`
    intro z
    show encL aE eE β γ z ∈ trS eE (ZC E ℓ β)
    rw [encL_apply]
    refine comp_mem_trS eE _ _ ((mem_ZC E ℓ β _).2 ⟨_, ?_, rfl⟩)
    exact Polynomial.degreeLT_mono hkℓ (interpL_deg aE _)
  · -- every element of `C_Z` is an encoded word modulo `C_X^⊥`
    intro c hc
    have hc' : c ∘ eE.symm ∈ ZC E ℓ β := hc
    obtain ⟨f, hf, hfc⟩ := (mem_ZC E ℓ β _).1 hc'
    refine ⟨fun j => f.eval ((aE j : A) : F) / γ j, ?_⟩
    rw [facCode_dualCX, mem_trS]
    set p := interpL aE (fun j => γ j * (Sum.elim (fun j => f.eval ((aE j : A) : F) / γ j)
      (0 : Empty → F) : Fin k ⊕ Empty → F) (Sum.inl j)) with hp
    have hp' : p = interpL aE (fun j => f.eval ((aE j : A) : F)) := by
      rw [hp]; congr 1; funext j
      simp only [Sum.elim_inl]
      field_simp [hγ j]
    refine (mem_XDC A E ℓ β _).2 ⟨f - p, ⟨Submodule.sub_mem _ hf
      (Polynomial.degreeLT_mono hkℓ (interpL_deg aE _)), ?_⟩, ?_⟩
    · intro a ha
      have hj : aE (aE.symm ⟨a, ha⟩) = ⟨a, ha⟩ := by simp
      have := interpL_eval aE (fun j => f.eval ((aE j : A) : F)) (aE.symm ⟨a, ha⟩)
      rw [hj] at this
      rw [Polynomial.eval_sub, hp', this, sub_self]
    · funext x
      have h1 := congrFun hfc x
      simp only [Function.comp_apply] at h1
      show (c - encL aE eE β γ _) (eE.symm x) = _
      rw [Pi.sub_apply, h1, encL_apply]
      simp only [Function.comp_apply, Equiv.apply_symm_apply, Polynomial.eval_sub]
      rw [← hp]
      ring
  · -- injectivity modulo `C_X^⊥`
    intro z hz
    rw [facCode_dualCX, mem_trS] at hz
    obtain ⟨g, ⟨hg, hgA⟩, hgz⟩ := (mem_XDC A E ℓ β _).1 hz
    set p := interpL aE (fun j => γ j * z (Sum.inl j)) with hp
    have hpg : p = g := by
      refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq E ?_ ?_
      · rw [hEc, ← Polynomial.mem_degreeLT]
        exact Polynomial.degreeLT_mono hℓn
          (Submodule.sub_mem _ (Polynomial.degreeLT_mono hkℓ (interpL_deg aE _)) hg)
      · intro x hx
        have h1 := congrFun hgz ⟨x, hx⟩
        simp only [Function.comp_apply] at h1
        change encL aE eE β γ z (eE.symm ⟨x, hx⟩) = _ at h1
        rw [encL_apply] at h1
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
        exact mul_left_cancel₀ (hβ ⟨x, hx⟩) h1
    funext s
    cases s with
    | inl j =>
      have h1 := interpL_eval aE (fun j => γ j * z (Sum.inl j)) j
      rw [← hp, hpg, hgA _ (aE j).2] at h1
      simp only [Pi.zero_apply]
      exact (mul_eq_zero.1 h1.symm).resolve_left (hγ j)
    | inr e => exact e.elim


/-! ### duality of factor codes (after the accepted proof of Lemma 4.3) -/

theorem finrank_map_of {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (S : Submodule F V)
    (hf : ∀ x ∈ S, f x = 0 → x = 0) :
    Module.finrank F (S.map f) = Module.finrank F S := by
  have hinj : Function.Injective (f.comp S.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (hf x x.2 hx)
  rw [← LinearMap.finrank_range_of_inj hinj, LinearMap.range_comp, Submodule.range_subtype]

theorem finrank_ev (E : Finset F) (k : ℕ) (hk : k ≤ E.card) :
    Module.finrank F ((Polynomial.degreeLT F k).map (AdvFTQC.Codes.evalOn1 F E)) = k := by
  rw [finrank_map_of, (Polynomial.degreeLTEquiv F k).finrank_eq, Module.finrank_fin_fun]
  intro p hp h0
  refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero E ?_ ?_
  · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.1 hp) (by exact_mod_cast hk)
  · intro x hx
    exact congrFun h0 ⟨x, hx⟩

theorem finrank_weight {P : Type} (β : P → F) (hβ : ∀ x, β x ≠ 0)
    (C : Submodule F (P → F)) :
    Module.finrank F (AdvFTQC.Codes.weightCode β C) = Module.finrank F C := by
  rw [AdvFTQC.Codes.weightCode, finrank_map_of]
  intro x _ h
  funext p
  have := congrFun h p
  simp only [AdvFTQC.Codes.hadamardMul, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
    mul_eq_zero] at this
  exact this.resolve_left (hβ p)

theorem mul_mem_degreeLT' {a b : ℕ} {f g : F[X]} (hf : f ∈ Polynomial.degreeLT F a)
    (hg : g ∈ Polynomial.degreeLT F b) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    f * g ∈ Polynomial.degreeLT F (a + b - 1) := by
  by_cases f0 : f = 0
  · simp [f0]
  by_cases g0 : g = 0
  · simp [g0]
  rw [Polynomial.mem_degreeLT] at hf hg ⊢
  rw [← Polynomial.natDegree_lt_iff_degree_lt f0] at hf
  rw [← Polynomial.natDegree_lt_iff_degree_lt g0] at hg
  rw [← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero f0 g0), Polynomial.natDegree_mul f0 g0]
  omega

theorem exists_w (E : Finset F) (hn : 1 ≤ E.card) :
    ∃ w : E → F, (∀ x, w x ≠ 0) ∧
      ∀ p ∈ Polynomial.degreeLT F (E.card - 1), w ⬝ᵥ AdvFTQC.Codes.evalOn1 F E p = 0 := by
  classical
  set C := (Polynomial.degreeLT F (E.card - 1)).map (AdvFTQC.Codes.evalOn1 F E) with hC
  have hdim : Module.finrank F (AdvFTQC.Codes.dual C) = 1 := by
    rw [cfinrank_dual, hC, finrank_ev E _ (Nat.sub_le _ _), Fintype.card_coe]
    omega
  have hne : AdvFTQC.Codes.dual C ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hdim; exact zero_ne_one hdim
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have horth : ∀ p ∈ Polynomial.degreeLT F (E.card - 1),
      w ⬝ᵥ AdvFTQC.Codes.evalOn1 F E p = 0 :=
    fun p hp => hw _ (Submodule.mem_map_of_mem hp)
  refine ⟨w, ?_, horth⟩
  intro x0 hx0
  apply hw0
  funext x1
  by_cases h10 : x1 = x0
  · rw [h10, hx0]; rfl
  set s : Finset F := ((E.erase x0.1).erase x1.1) with hs
  have hsc : s.card = E.card - 2 := by
    rw [hs, Finset.card_erase_of_mem, Finset.card_erase_of_mem x0.2]
    · omega
    · exact Finset.mem_erase.2 ⟨fun h => h10 (Subtype.ext h), x1.2⟩
  have hmem : Lagrange.nodal s id ∈ Polynomial.degreeLT F (E.card - 1) := by
    rw [Polynomial.mem_degreeLT, Lagrange.degree_nodal, hsc]
    have : 2 ≤ E.card := by
      have h2 : ({x0.1, x1.1} : Finset F) ⊆ E := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact x0.2
        · rw [Finset.mem_singleton.1 hy]; exact x1.2
      have := Finset.card_le_card h2
      rwa [Finset.card_pair (fun h => h10 (Subtype.ext h.symm))] at this
    exact_mod_cast (by omega : E.card - 2 < E.card - 1)
  have h := horth _ hmem
  rw [dotProduct, Finset.sum_eq_single x1] at h
  · have hev : (AdvFTQC.Codes.evalOn1 F E (Lagrange.nodal s id)) x1 ≠ 0 := by
      show (Lagrange.nodal s id).eval x1.1 ≠ 0
      rw [Lagrange.eval_nodal]
      refine Finset.prod_ne_zero_iff.2 fun y hy => sub_ne_zero.2 ?_
      intro h'
      rw [hs] at hy
      simp only [id] at h'
      rw [← h'] at hy
      simp at hy
    exact (mul_eq_zero.1 h).resolve_right hev
  · intro b _ hb
    by_cases hb0 : b = x0
    · rw [hb0, hx0, zero_mul]
    · have : b.1 ∈ s := by
        rw [hs]
        exact Finset.mem_erase.2 ⟨fun h => hb (Subtype.ext h),
          Finset.mem_erase.2 ⟨fun h => hb0 (Subtype.ext h), b.2⟩⟩
      show w b * (Lagrange.nodal s id).eval b.1 = 0
      rw [Lagrange.eval_nodal, Finset.prod_eq_zero this (by simp), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem finrankV_ge (m : ℕ) (A : Finset F) :
    m - A.card ≤ Module.finrank F
      (AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F)) := by
  classical
  let π : F[X] := Lagrange.nodal A id
  let S := (Polynomial.degreeLT F (m - A.card)).map (LinearMap.mulLeft F π)
  have hS : S ≤ AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_polyV]
    refine ⟨?_, fun a ha => ?_⟩
    · show π * q ∈ _
      rw [SetLike.mem_coe] at hq
      by_cases q0 : q = 0
      · simp [q0]
      rw [Polynomial.mem_degreeLT] at hq ⊢
      rw [← Polynomial.natDegree_lt_iff_degree_lt q0] at hq
      rw [← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero Lagrange.nodal_ne_zero q0),
        Polynomial.natDegree_mul Lagrange.nodal_ne_zero q0, Lagrange.natDegree_nodal]
      omega
    · show (π * q).eval a = 0
      rw [Polynomial.eval_mul]
      have : π.eval a = 0 := by
        have := Lagrange.eval_nodal_at_node (v := (id : F → F)) ha
        simpa using this
      rw [this, zero_mul]
  have h1 : Module.finrank F S = m - A.card := by
    rw [finrank_map_of, (Polynomial.degreeLTEquiv F _).finrank_eq, Module.finrank_fin_fun]
    intro q _ h
    exact (mul_eq_zero.1 h).resolve_left Lagrange.nodal_ne_zero
  have hle : AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F) ≤
      Polynomial.degreeLT F m := fun p hp => ((mem_polyV m A p).1 hp).1
  have : Module.Finite F (Polynomial.degreeLT F m) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F m).symm
  have : Module.Finite F
      (AdvFTQC.Codes.polySpace1Vanishing F (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F)) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective _)
  rw [← h1]
  exact Submodule.finrank_mono hS

theorem exists_W (S : Finset F) (hS : 1 ≤ S.card) :
    ∃ W : F → F, (∀ x ∈ S, W x ≠ 0) ∧
      ∀ p ∈ Polynomial.degreeLT F (S.card - 1), ∑ x ∈ S, W x * p.eval x = 0 := by
  classical
  obtain ⟨w, hw, horth⟩ := exists_w S hS
  refine ⟨fun x => if h : x ∈ S then w ⟨x, h⟩ else 1, fun x hx => by simp [hx, hw], ?_⟩
  intro p hp
  rw [← Finset.sum_coe_sort S]
  have := horth p hp
  rw [dotProduct] at this
  rw [← this]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [x.2, AdvFTQC.Codes.evalOn1]

theorem sumE_of_W (E A : Finset F) (hdis : Disjoint A E) (W : F → F)
    (hW : ∀ p ∈ Polynomial.degreeLT F ((E ∪ A).card - 1), ∑ x ∈ E ∪ A, W x * p.eval x = 0)
    (p : F[X]) (hp : p ∈ Polynomial.degreeLT F ((E ∪ A).card - 1)) :
    ∑ x : E, W x * p.eval (x : F) = - ∑ a ∈ A, W a * p.eval a := by
  classical
  rw [Finset.sum_coe_sort E (fun x => W x * p.eval x)]
  have h := hW p hp
  rw [Finset.sum_union hdis.symm] at h
  linear_combination h

/-- the factor code with weights `β' = W / β` and degree `n + k − ℓ` is the dualization -/
theorem factor_dual_W (ℓ : ℕ) (A E : Finset F) (β : E → F)
    (hpos : 0 < ℓ) (hdis : Disjoint A E) (hkl : A.card ≤ ℓ) (hln : ℓ ≤ E.card)
    (hβ : ∀ x, β x ≠ 0) (W : F → F) (hW0 : ∀ x ∈ E ∪ A, W x ≠ 0)
    (hW : ∀ p ∈ Polynomial.degreeLT F ((E ∪ A).card - 1), ∑ x ∈ E ∪ A, W x * p.eval x = 0) :
    ZC E (E.card + A.card - ℓ) (fun x => W x / β x) = AdvFTQC.Codes.dual (XDC A E ℓ β) ∧
      AdvFTQC.Codes.dual (XDC A E (E.card + A.card - ℓ) (fun x => W x / β x)) = ZC E ℓ β := by
  classical
  have hcard : (E ∪ A).card = E.card + A.card := Finset.card_union_of_disjoint hdis.symm
  have hWE : ∀ x : E, W x ≠ 0 := fun x => hW0 x (Finset.mem_union_left _ x.2)
  have hβ' : ∀ x : E, W (x : F) / β x ≠ 0 := fun x => div_ne_zero (hWE x) (hβ x)
  have key : ∀ f g : F[X], f ∈ Polynomial.degreeLT F ℓ →
      g ∈ Polynomial.degreeLT F (E.card + A.card - ℓ) → (∀ a ∈ A, (g * f).eval a = 0) →
      (AdvFTQC.Codes.hadamardMul (fun x : E => W (x : F) / β x) (AdvFTQC.Codes.evalOn1 F E g)) ⬝ᵥ
        (AdvFTQC.Codes.hadamardMul β (AdvFTQC.Codes.evalOn1 F E f)) = 0 := by
    intro f g hf hg hA
    have hm : g * f ∈ Polynomial.degreeLT F ((E ∪ A).card - 1) := by
      by_cases f0 : f = 0
      · simp [f0]
      by_cases g0 : g = 0
      · simp [g0]
      rw [Polynomial.mem_degreeLT] at hf hg ⊢
      rw [← Polynomial.natDegree_lt_iff_degree_lt f0] at hf
      rw [← Polynomial.natDegree_lt_iff_degree_lt g0] at hg
      rw [← Polynomial.natDegree_lt_iff_degree_lt (mul_ne_zero g0 f0),
        Polynomial.natDegree_mul g0 f0, hcard]
      omega
    have h := sumE_of_W E A hdis W hW _ hm
    rw [Finset.sum_eq_zero (s := A) (fun a ha => by rw [hA a ha, mul_zero]), neg_zero] at h
    rw [← h, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [AdvFTQC.Codes.hadamardMul, AdvFTQC.Codes.evalOn1, LinearMap.coe_mk, AddHom.coe_mk,
      Polynomial.eval_mul]
    field_simp [hβ x]
  have hinjV : ∀ m, m ≤ E.card → ∀ p ∈ AdvFTQC.Codes.polySpace1Vanishing F
      (Set.Ico (0 : ℝ) (m : ℝ)) (A : Set F), AdvFTQC.Codes.evalOn1 F E p = 0 → p = 0 := by
    intro m hm p hp h0
    refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero E ?_ ?_
    · exact lt_of_lt_of_le (Polynomial.mem_degreeLT.1 ((mem_polyV m A p).1 hp).1)
        (by exact_mod_cast hm)
    · intro x hx
      exact congrFun h0 ⟨x, hx⟩
  have hVℓ := finrankV_ge ℓ A
  have hVm := finrankV_ge (E.card + A.card - ℓ) A
  refine ⟨?_, ?_⟩
  · apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩ _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, polySpace_eq] at hg
      rw [SetLike.mem_coe, mem_polyV] at hf
      exact key f g hf.1 hg fun a ha => by rw [Polynomial.eval_mul, hf.2 a ha, mul_zero]
    · rw [cfinrank_dual, XDC, finrank_weight _ hβ, finrank_map_of _ _ (hinjV ℓ hln), ZC,
        finrank_weight _ hβ', polySpace_eq, finrank_ev _ _ (by omega), Fintype.card_coe]
      omega
  · symm
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩ _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, polySpace_eq] at hf
      rw [SetLike.mem_coe, mem_polyV] at hg
      rw [dotProduct_comm]
      exact key f g hf hg.1 fun a ha => by rw [Polynomial.eval_mul, hg.2 a ha, zero_mul]
    · rw [cfinrank_dual, XDC, finrank_weight _ hβ', finrank_map_of _ _ (hinjV _ (by omega)), ZC,
        finrank_weight _ hβ, polySpace_eq, finrank_ev _ _ hln, Fintype.card_coe]
      omega


theorem eq_zero_of_mem_degreeLT_zero {p : F[X]} (h : p ∈ Polynomial.degreeLT F 0) : p = 0 := by
  by_contra hp
  rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hp] at h
  exact absurd h (by exact_mod_cast Nat.not_lt_zero _)

/-- a dual pair of factor codes with dual encodings (Definition 6.5, Item 3) -/
theorem dual_pair {n k : ℕ} (A E : Finset F) (hAE : Disjoint A E) (aE : Fin k ≃ A)
    (eE : Fin n ≃ E) (ℓ : ℕ) (hpos : 0 < ℓ) (hkℓ : k ≤ ℓ) (hℓn : ℓ ≤ n) :
    ∃ (β' : E → F) (γ' : Fin k → F), (∀ x, β' x ≠ 0) ∧ (∀ j, γ' j ≠ 0) ∧
      AdvFTQC.LargeAlphabet.IsDualEncoding (facCode A E aE eE ℓ (fun _ => 1) (fun _ => 1))
        (facCode A E aE eE (n + k - ℓ) β' γ') := by
  classical
  have hEc : E.card = n := card_of_equiv eE
  have hAc : A.card = k := by
    have := Fintype.card_congr aE
    simpa using this.symm
  have hcard : (E ∪ A).card = n + k := by
    rw [Finset.card_union_of_disjoint hAE.symm, hEc, hAc]
  obtain ⟨W, hW0, hW⟩ := exists_W (E ∪ A) (by omega)
  have hWE : ∀ x : E, W x ≠ 0 := fun x => hW0 x (Finset.mem_union_left _ x.2)
  have hWA : ∀ j : Fin k, W ((aE j : A) : F) ≠ 0 :=
    fun j => hW0 _ (Finset.mem_union_right _ (aE j).2)
  obtain ⟨hZ, hX⟩ := factor_dual_W ℓ A E (fun _ => 1) hpos hAE (by omega) (by omega)
    (fun _ => one_ne_zero) W hW0 hW
  rw [hEc, hAc] at hZ hX
  set β' : E → F := fun x => W x / (fun _ => (1 : F)) x with hβ'
  have hβ'0 : ∀ x, β' x ≠ 0 := fun x => by simp [hβ', hWE x]
  set γ' : Fin k → F := fun j => -(W ((aE j : A) : F))⁻¹ with hγ'
  have hγ'0 : ∀ j, γ' j ≠ 0 := fun j => by simp [hγ', hWA j]
  refine ⟨β', γ', hβ'0, hγ'0, (facCode_good A E aE eE ℓ hkℓ hℓn _ (fun _ => one_ne_zero) _
    (fun _ => one_ne_zero)).2, ?_, (facCode_good A E aE eE (n + k - ℓ) (by omega) (by omega) β'
    hβ'0 γ' hγ'0).2, ?_⟩
  · show (⟨trS eE (AdvFTQC.Codes.dual (XDC A E (n + k - ℓ) β')), trS eE (ZC E (n + k - ℓ) β')⟩ :
        AdvFTQC.LargeAlphabet.CSSCode F (Fin n)) =
      ⟨trS eE (ZC E ℓ (fun _ => 1)), trS eE (AdvFTQC.Codes.dual (XDC A E ℓ (fun _ => 1)))⟩
    rw [hX, hZ]
  · intro x x'
    change encL aE eE (fun _ => 1) (fun _ => 1) x ⬝ᵥ encL aE eE β' γ' x' = x ⬝ᵥ x'
    rw [encL_apply, encL_apply, comp_equiv_dotProduct_comp_equiv]
    set p := interpL aE (fun j => (1 : F) * x (Sum.inl j)) with hp
    set p' := interpL aE (fun j => γ' j * x' (Sum.inl j)) with hp'
    have hpp : p * p' ∈ Polynomial.degreeLT F ((E ∪ A).card - 1) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · have : p = 0 :=
          eq_zero_of_mem_degreeLT_zero (Polynomial.degreeLT_mono (le_of_eq hk0) (interpL_deg aE _))
        rw [this, zero_mul]; exact Submodule.zero_mem _
      · have := mul_mem_degreeLT' (interpL_deg aE (fun j => (1 : F) * x (Sum.inl j)))
          (interpL_deg aE (fun j => γ' j * x' (Sum.inl j))) hk0 hk0
        refine Polynomial.degreeLT_mono ?_ this
        rw [hcard]; omega
    have h1 : (fun y : E => (fun _ => (1 : F)) y * p.eval (y : F)) ⬝ᵥ
        (fun y : E => β' y * p'.eval (y : F)) = ∑ y : E, W y * (p * p').eval (y : F) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hβ', Polynomial.eval_mul]
      ring
    rw [h1, sumE_of_W E A hAE W hW _ hpp, ← Finset.sum_coe_sort A]
    rw [← Equiv.sum_comp aE (fun a : A => W (a : F) * (p * p').eval (a : F))]
    simp only [Polynomial.eval_mul]
    rw [dotProduct, Fintype.sum_sum_type]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hp, hp', interpL_eval, interpL_eval]
    simp only [hγ']
    field_simp [hWA j]

/-- a multiplicative triple of factor codes (Definition 6.5, Item 4) -/
theorem mult_triple {n k : ℕ} (A E : Finset F) (aE : Fin k ≃ A) (eE : Fin n ≃ E) (L : ℕ)
    (hL : 1 ≤ L) (hkL : k ≤ L) :
    AdvFTQC.LargeAlphabet.IsMultiplicativeTriple (facCode A E aE eE L (fun _ => 1) (fun _ => 1))
      (facCode A E aE eE L (fun _ => 1) (fun _ => 1))
      (facCode A E aE eE (2 * L - 1) (fun _ => 1) (fun _ => 1)) := by
  intro x₁ x₂ s₁ hs₁ s₂ hs₂
  have hs₁' : s₁ ∈ trS eE (XDC A E L (fun _ => 1)) := by
    rw [← facCode_dualCX A E aE eE L (fun _ => 1) (fun _ => 1)]
    exact (Submodule.mem_inf.1 hs₁).2
  have hs₂' : s₂ ∈ trS eE (XDC A E L (fun _ => 1)) := by
    rw [← facCode_dualCX A E aE eE L (fun _ => 1) (fun _ => 1)]
    exact (Submodule.mem_inf.1 hs₂).2
  obtain ⟨g₁, ⟨hg₁, hg₁A⟩, hg₁s⟩ := (mem_XDC A E L _ _).1 ((mem_trS eE _ _).1 hs₁')
  obtain ⟨g₂, ⟨hg₂, hg₂A⟩, hg₂s⟩ := (mem_XDC A E L _ _).1 ((mem_trS eE _ _).1 hs₂')
  set p₁ := interpL aE (fun j => (1 : F) * (Sum.elim x₁ (0 : Empty → F) : Fin k ⊕ Empty → F)
    (Sum.inl j)) with hp₁
  set p₂ := interpL aE (fun j => (1 : F) * (Sum.elim x₂ (0 : Empty → F) : Fin k ⊕ Empty → F)
    (Sum.inl j)) with hp₂
  set p₃ := interpL aE (fun j => (1 : F) * (Sum.elim (x₁ * x₂) (0 : Empty → F) :
    Fin k ⊕ Empty → F) (Sum.inl j)) with hp₃
  have hv : ((facCode A E aE eE L (fun _ => 1) (fun _ => 1)).enc (Sum.elim x₁ 0) + s₁) *
      ((facCode A E aE eE L (fun _ => 1) (fun _ => 1)).enc (Sum.elim x₂ 0) + s₂) -
      (facCode A E aE eE (2 * L - 1) (fun _ => 1) (fun _ => 1)).enc (Sum.elim (x₁ * x₂) 0) ∈
      trS eE (XDC A E (2 * L - 1) (fun _ => 1)) := by
    rw [mem_trS]
    refine (mem_XDC A E _ _ _).2 ⟨(p₁ + g₁) * (p₂ + g₂) - p₃, ⟨?_, ?_⟩, ?_⟩
    · have hp₁d : p₁ ∈ Polynomial.degreeLT F L :=
        Polynomial.degreeLT_mono hkL (interpL_deg aE _)
      have hp₂d : p₂ ∈ Polynomial.degreeLT F L :=
        Polynomial.degreeLT_mono hkL (interpL_deg aE _)
      have hp₃d : p₃ ∈ Polynomial.degreeLT F (2 * L - 1) :=
        Polynomial.degreeLT_mono (by omega) (interpL_deg aE _)
      refine Submodule.sub_mem _ ?_ hp₃d
      have := mul_mem_degreeLT' (Submodule.add_mem _ hp₁d hg₁) (Submodule.add_mem _ hp₂d hg₂) hL hL
      refine Polynomial.degreeLT_mono ?_ this
      omega
    · intro a ha
      have hj : aE (aE.symm ⟨a, ha⟩) = ⟨a, ha⟩ := by simp
      have e1 := interpL_eval aE (fun j => (1 : F) * (Sum.elim x₁ (0 : Empty → F) :
        Fin k ⊕ Empty → F) (Sum.inl j)) (aE.symm ⟨a, ha⟩)
      have e2 := interpL_eval aE (fun j => (1 : F) * (Sum.elim x₂ (0 : Empty → F) :
        Fin k ⊕ Empty → F) (Sum.inl j)) (aE.symm ⟨a, ha⟩)
      have e3 := interpL_eval aE (fun j => (1 : F) * (Sum.elim (x₁ * x₂) (0 : Empty → F) :
        Fin k ⊕ Empty → F) (Sum.inl j)) (aE.symm ⟨a, ha⟩)
      rw [hj] at e1 e2 e3
      simp only at e1 e2 e3
      rw [← hp₁] at e1; rw [← hp₂] at e2; rw [← hp₃] at e3
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, e1, e2, e3,
        hg₁A a ha, hg₂A a ha, Sum.elim_inl, Pi.mul_apply]
      ring
    · funext y
      have h1 := congrFun hg₁s y
      have h2 := congrFun hg₂s y
      simp only [Function.comp_apply] at h1 h2
      simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
      change (encL aE eE (fun _ => 1) (fun _ => 1) (Sum.elim x₁ 0) (eE.symm y) + s₁ (eE.symm y)) *
          (encL aE eE (fun _ => 1) (fun _ => 1) (Sum.elim x₂ 0) (eE.symm y) + s₂ (eE.symm y)) -
          encL aE eE (fun _ => 1) (fun _ => 1) (Sum.elim (x₁ * x₂) 0) (eE.symm y) = _
      rw [encL_apply, encL_apply, encL_apply, h1, h2]
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rw [← hp₁, ← hp₂, ← hp₃]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add]
      ring
  refine Submodule.mem_inf.2 ⟨trS_mono eE (XDC_le_ZC _ _ _ _) hv, ?_⟩
  rw [facCode_dualCX]
  exact hv


/-! ### numerical helpers -/

theorem ofReal_le_enat {d : ℕ∞} {m : ℕ} {r : ℝ} (hr : r ≤ m) (hd : (m : ℕ∞) ≤ d) :
    ENNReal.ofReal r ≤ ((d : ℕ∞) : ℝ≥0∞) := by
  calc ENNReal.ofReal r ≤ ENNReal.ofReal (m : ℝ) := ENNReal.ofReal_le_ofReal hr
    _ = ((m : ℕ∞) : ℝ≥0∞) := by rw [ENNReal.ofReal_natCast, ENat.toENNReal_coe]
    _ ≤ (d : ℝ≥0∞) := ENat.toENNReal_le.2 hd

theorem codeDistance_ge {N : Type} [Fintype N] (W : Submodule F (N → F)) (m : ℕ)
    (h : ∀ w ∈ W, w ≠ 0 → m ≤ hammingNorm w) : (m : ℕ∞) ≤ AdvFTQC.Codes.codeDistance W := by
  unfold AdvFTQC.Codes.codeDistance
  exact le_iInf₂ fun w hw => le_iInf fun h0 => by exact_mod_cast h w hw h0

theorem nat_div8_le {n m : ℕ} (h : n ≤ 8 * m) : (n : ℝ) / 8 ≤ (m : ℝ) := by
  rw [div_le_iff₀ (by norm_num)]
  have : ((n : ℕ) : ℝ) ≤ ((8 * m : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

theorem prod_bound {ι : Type} (I : Finset ι) (f : ι → ℕ) (n : ℕ) (h : ∀ i ∈ I, n ≤ 8 * f i) :
    ((n : ℝ) / 8) ^ I.card ≤ ((∏ i ∈ I, f i : ℕ) : ℝ) := by
  rw [Nat.cast_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i hi => nat_div8_le (h i hi))

/-! ### the main construction -/

theorem main (u n k : ℕ) (hn : 8 ≤ n) (hk : 8 * k ≤ n)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀)
    (n' : Fin u → ℕ) (hn' : ∀ i, n ≤ n' i) (hq : Fintype.card F = q₀ ^ ∏ i, n' i) :
    ∃ 𝒞 : Fin u → Set (AdvFTQC.LargeAlphabet.EncodedCode F (Fin n) (Fin k) Empty),
      AdvFTQC.LargeAlphabet.IsSuitableFT 𝒞 (AdvFTQC.LargeAlphabet.dPar n) := by
  -- the sets `A i`, `E i` (Theorem 4.2 when `k > 0`)
  have hAE : ∃ A E : Fin u → Finset F,
      (∀ i, (A i).card = k ∧ (E i).card = n ∧ Disjoint (A i) (E i)) ∧
      (0 < k → ∀ ℓ : Fin u → ℕ, (∀ i, k ≤ ℓ i ∧ ℓ i ≤ n) →
        ∀ β : ∀ i, E i → F, (∀ i x, β i x ≠ 0) → ∀ I : Finset (Fin u), I.Nonempty →
          ((∏ i ∈ I, (ℓ i - k + 1) : ℕ) : ℕ∞) ≤
            ((⟨ℓ, A, E, β⟩ : AdvFTQC.Codes.PolyEvalData F (Fin u)).restrict I).code.xDistance ∧
          ((∏ i ∈ I, (n - ℓ i + 1) : ℕ) : ℕ∞) ≤
            ((⟨ℓ, A, E, β⟩ : AdvFTQC.Codes.PolyEvalData F (Fin u)).restrict I).code.zDistance) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have hcardF : n ≤ (Finset.univ : Finset F).card := by
        rw [Finset.card_univ, hq]
        have h1 : 1 ≤ ∏ i, n' i := by
          rw [Nat.one_le_iff_ne_zero]
          exact Finset.prod_ne_zero_iff.2 fun i _ => by have := hn' i; omega
        calc n ≤ q₀ := hq₀n
          _ = q₀ ^ 1 := (pow_one _).symm
          _ ≤ q₀ ^ ∏ i, n' i := Nat.pow_le_pow_right (by omega) h1
      obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hcardF
      refine ⟨fun _ => ∅, fun _ => S, fun i => ⟨by simp [hk0], hS, Finset.disjoint_empty_left _⟩, ?_⟩
      intro h; omega
    · rcases Nat.eq_zero_or_pos u with hu0 | hu0
      · subst hu0
        refine ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
        intro _ _ _ _ _ I hI
        obtain ⟨i, _⟩ := hI
        exact i.elim0
      · obtain ⟨A, E, hcard, hmain⟩ := AdvFTQC.Codes.theorem_4_2 u hu0 (fun _ => k) (fun _ => n)
          (fun _ => hk0) (fun _ => by omega) q₀ hq₀ (fun _ => hq₀n) n' hn' hq
        refine ⟨A, E, fun i => ⟨(hcard i).1, (hcard i).2, ?_⟩, ?_⟩
        · have := (hmain (fun _ => n) (fun _ => ⟨by omega, le_rfl⟩) (fun _ _ => 1)
            (fun _ _ => one_ne_zero) {i}).1
          exact (this ⟨i, Finset.mem_singleton_self i⟩).2.1
        · intro _ ℓ hℓ β hβ I _
          have := hmain ℓ hℓ β hβ I
          exact ⟨this.2.1, this.2.2⟩
  obtain ⟨A, E, hcard, hdist⟩ := hAE
  have eE : ∀ i, Fin n ≃ E i := fun i =>
    (Fintype.equivFinOfCardEq (by simp [(hcard i).2.1])).symm
  have aE : ∀ i, Fin k ≃ A i := fun i =>
    (Fintype.equivFinOfCardEq (by simp [(hcard i).1])).symm
  set L := n / 4 with hL
  have hkL : k ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  have hLn : 2 * L ≤ n := by omega
  let Mem : ∀ i, AdvFTQC.LargeAlphabet.EncodedCode F (Fin n) (Fin k) Empty → Prop := fun i C =>
    C.toCSSCode.IsNonSubsystem ∧ C.IsCSSEncoding ∧ ∃ (ℓ : ℕ) (β : E i → F), L ≤ ℓ ∧
      ℓ ≤ n + k - L ∧ (∀ x, β x ≠ 0) ∧
      C.CX = trS (eE i) (AdvFTQC.Codes.dual (XDC (A i) (E i) ℓ β)) ∧
      C.CZ = trS (eE i) (ZC (E i) ℓ β)
  have hfacMem : ∀ i (ℓ : ℕ) (β : E i → F) (γ : Fin k → F), L ≤ ℓ → ℓ ≤ n + k - L →
      (∀ x, β x ≠ 0) → (∀ j, γ j ≠ 0) → Mem i (facCode (A i) (E i) (aE i) (eE i) ℓ β γ) := by
    intro i ℓ β γ h1 h2 hβ hγ
    obtain ⟨hns, hcss⟩ := facCode_good (A i) (E i) (aE i) (eE i) ℓ (by omega) (by omega) β hβ γ hγ
    exact ⟨hns, hcss, ℓ, β, h1, h2, hβ, rfl, rfl⟩
  refine ⟨fun i => {C | Mem i C}, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i C hC
    exact ⟨hC.1, hC.2.1⟩
  · intro i C hC
    obtain ⟨-, -, ℓ, β, hLℓ, hℓU, hβ, hCX, hCZ⟩ := hC
    have hAc := (hcard i).1
    have hEc := (hcard i).2.1
    constructor
    · rw [hCX, codeDistance_trS]
      refine ofReal_le_enat (m := ℓ + 1 - k) ?_ (codeDistance_ge _ _ fun w hw h0 => ?_)
      · simp only [AdvFTQC.LargeAlphabet.dPar, pow_one]
        exact nat_div8_le (by omega)
      · have := dualXDC_dist (A i) (E i) (hcard i).2.2 ℓ β hβ w hw h0
        omega
    · rw [hCZ, codeDistance_trS]
      refine ofReal_le_enat (m := n + 1 - ℓ) ?_ (codeDistance_ge _ _ fun w hw h0 => ?_)
      · simp only [AdvFTQC.LargeAlphabet.dPar, pow_one]
        exact nat_div8_le (by omega)
      · have := ZC_dist (E i) ℓ β hβ w hw h0
        omega
  · intro I hI K' _ _ D hD
    obtain ⟨Ci, hCi, hPE⟩ := hD
    have hcss := hPE.2.1
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have hdualeq : ∀ j : I, AdvFTQC.LargeAlphabet.dual (Ci j).CX = (Ci j).CZ := by
        intro j
        obtain ⟨-, -, ℓ, β, -, -, -, hCX, hCZ⟩ := hCi j
        have hA0 : A j.1 = ∅ := Finset.card_eq_zero.1 ((hcard j.1).1.trans hk0)
        rw [hCX, hCZ, dual_trS, cdual_dual, hA0, XDC_empty]
      obtain ⟨i₀, hi₀⟩ := hI
      have hX : D.CX ≤ AdvFTQC.LargeAlphabet.dual D.CZ := by
        rw [hcss]
        refine tensor_orth ⟨i₀, hi₀⟩ _ _ (fun j c hc d hd => ?_)
        rw [← hdualeq j] at hd
        rw [dotProduct_comm]
        exact hd c hc
      have hZ : D.CZ ≤ AdvFTQC.LargeAlphabet.dual D.CX := by
        rw [hcss]
        refine tensor_orth ⟨i₀, hi₀⟩ _ _ (fun j d hd c hc => ?_)
        rw [← hdualeq j] at hd
        exact hd c hc
      show ENNReal.ofReal _ ≤ ((AdvFTQC.LargeAlphabet.CSSCode.dist D.toCSSCode : ℕ∞) : ℝ≥0∞)
      unfold AdvFTQC.LargeAlphabet.CSSCode.dist
      rw [distX_top _ hX, distZ_top _ hZ, min_self, ENat.toENNReal_top]
      exact le_top
    · have hmem : ∀ j : I, ∃ (ℓ : ℕ) (β : E j.1 → F), L ≤ ℓ ∧ ℓ ≤ n + k - L ∧
          (∀ x, β x ≠ 0) ∧
          (Ci j).CX = trS (eE j.1) (AdvFTQC.Codes.dual (XDC (A j.1) (E j.1) ℓ β)) ∧
          (Ci j).CZ = trS (eE j.1) (ZC (E j.1) ℓ β) := fun j => (hCi j).2.2
      choose ℓf βf hLf hUf hβf hXf hZf using hmem
      let ℓ' : Fin u → ℕ := fun i => if h : i ∈ I then ℓf ⟨i, h⟩ else L
      let β' : ∀ i, E i → F := fun i => if h : i ∈ I then βf ⟨i, h⟩ else fun _ => 1
      have hℓ'j : ∀ j : I, ℓ' j.1 = ℓf j := fun j => by simp [ℓ', j.2]
      have hβ'j : ∀ j : I, β' j.1 = βf j := fun j => by simp [β', j.2]
      have hℓ'b : ∀ i, k ≤ ℓ' i ∧ ℓ' i ≤ n := by
        intro i
        by_cases h : i ∈ I
        · have := hLf ⟨i, h⟩; have := hUf ⟨i, h⟩; simp only [ℓ', dif_pos h]; omega
        · simp only [ℓ', dif_neg h]; omega
      have hβ'0 : ∀ i x, β' i x ≠ 0 := by
        intro i x
        by_cases h : i ∈ I
        · simp only [β', dif_pos h]; exact hβf ⟨i, h⟩ x
        · simp only [β', dif_neg h]; exact one_ne_zero
      obtain ⟨hxd, hzd⟩ := hdist hk0 ℓ' hℓ'b β' hβ'0 I hI
      have hfacX : ∀ j : I, (Ci j).CX =
          trS (eE j.1) (AdvFTQC.Codes.dual (XDC (A j.1) (E j.1) (ℓ' j.1) (β' j.1))) := by
        intro j
        rw [hXf j, hℓ'j, hβ'j]
      have hfacZ : ∀ j : I, (Ci j).CZ = trS (eE j.1) (ZC (E j.1) (ℓ' j.1) (β' j.1)) := by
        intro j
        rw [hZf j, hℓ'j, hβ'j]
      have hDcss : D.toCSSCode =
          ⟨trS (Equiv.piCongrRight fun j : I => eE j.1) (AdvFTQC.Codes.tensorCode
              fun j : I => AdvFTQC.Codes.dual (XDC (A j.1) (E j.1) (ℓ' j.1) (β' j.1))),
            trS (Equiv.piCongrRight fun j : I => eE j.1) (AdvFTQC.Codes.tensorCode
              fun j : I => ZC (E j.1) (ℓ' j.1) (β' j.1))⟩ := by
        rw [hcss]
        show (⟨AdvFTQC.LargeAlphabet.tensorCode fun j => (Ci j).CX,
          AdvFTQC.LargeAlphabet.tensorCode fun j => (Ci j).CZ⟩ :
            AdvFTQC.LargeAlphabet.CSSCode F (I → Fin n)) = _
        rw [show (fun j => (Ci j).CX) = fun j =>
            trS (eE j.1) (AdvFTQC.Codes.dual (XDC (A j.1) (E j.1) (ℓ' j.1) (β' j.1))) from
            funext hfacX,
          show (fun j => (Ci j).CZ) = fun j => trS (eE j.1) (ZC (E j.1) (ℓ' j.1) (β' j.1)) from
            funext hfacZ, tensorCode_trS, tensorCode_trS]
      show ENNReal.ofReal _ ≤ ((AdvFTQC.LargeAlphabet.CSSCode.dist D.toCSSCode : ℕ∞) : ℝ≥0∞)
      rw [hDcss]
      unfold AdvFTQC.LargeAlphabet.CSSCode.dist
      rw [distX_trS, distZ_trS]
      refine ofReal_le_enat (m := min (∏ i ∈ I, (ℓ' i - k + 1)) (∏ i ∈ I, (n - ℓ' i + 1))) ?_ ?_
      · rw [Nat.cast_min]
        refine le_min (prod_bound I _ n fun i _ => ?_) (prod_bound I _ n fun i _ => ?_)
        · have := hℓ'b i
          by_cases h : i ∈ I
          · have h1 := hLf ⟨i, h⟩; have h2 := hUf ⟨i, h⟩
            simp only [ℓ', dif_pos h] at this ⊢; omega
          · simp only [ℓ', dif_neg h] at this ⊢; omega
        · have := hℓ'b i
          by_cases h : i ∈ I
          · have h1 := hLf ⟨i, h⟩; have h2 := hUf ⟨i, h⟩
            simp only [ℓ', dif_pos h] at this ⊢; omega
          · simp only [ℓ', dif_neg h] at this ⊢; omega
      · refine le_min (le_trans ?_ hxd) (le_trans ?_ hzd)
        · exact_mod_cast min_le_left _ _
        · exact_mod_cast min_le_right _ _
  · intro i
    obtain ⟨β', γ', hβ', hγ', hdual⟩ := dual_pair (A i) (E i) (hcard i).2.2 (aE i) (eE i) L
      (by omega) hkL (by omega)
    exact ⟨_, hfacMem i L _ _ le_rfl (by omega) (fun _ => one_ne_zero) (fun _ => one_ne_zero),
      _, hfacMem i (n + k - L) β' γ' (by omega) le_rfl hβ' hγ', hdual⟩
  · intro i
    have hm1 := hfacMem i L (fun _ => 1) (fun _ => 1) le_rfl (by omega) (fun _ => one_ne_zero)
      (fun _ => one_ne_zero)
    have hm3 := hfacMem i (2 * L - 1) (fun _ => 1) (fun _ => 1) (by omega) (by omega)
      (fun _ => one_ne_zero) (fun _ => one_ne_zero)
    exact ⟨_, hm1, _, hm1, _, hm3, mult_triple (A i) (E i) (aE i) (eE i) L (by omega) hkL⟩

end L67

open AdvFTQC.LargeAlphabet

/-- **Lemma 6.7** (arXiv:2608.16857v2, p. 67). For every `u, n, k ∈ ℕ` with `n ≥ 8`, `k ≤ n/8` and
every `q = q₀^{∏_{i ∈ [u]} n'_i}` with `q₀ ≥ n` a prime power and each `n'_i ≥ n` an integer (`F` a
finite field with `q` elements), there exist families `C^i`, `i ∈ [u]`, of `[[n, k]]_q` CSS
non-subsystem codes with CSS encoding maps such that `C^* = ⊔_{I ⊆ [u]} C^I` is suitable for fault
tolerance (Definition 6.5) with parameters `(q, u, n, k, d = (d_1, …, d_u))` for `d_i = (n/8)^i`. -/
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (u n k : ℕ) (hn : 8 ≤ n) (hk : 8 * k ≤ n)
    (q₀ : ℕ) (hq₀ : IsPrimePow q₀) (hq₀n : n ≤ q₀)
    (n' : Fin u → ℕ) (hn' : ∀ i, n ≤ n' i) (hq : Fintype.card F = q₀ ^ ∏ i, n' i) :
    ∃ 𝒞 : Fin u → Set (EncodedCode F (Fin n) (Fin k) Empty), IsSuitableFT 𝒞 (dPar n) :=
  L67.main u n k hn hk q₀ hq₀ hq₀n n' hn' hq
