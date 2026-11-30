-- Prove2me | solution 1 for PhyloCSP.proposition_7_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:28:03.233785+00:00
-- url     : https://prove2.me/submissions/e725bc5b-5c6c-4927-bfd0-3b4f7d596023

import Mathlib
import Definitions.hex_35.hex_0c.Def_PhyloCSP_Consistent
import Definitions.hex_0e.hex_a0.Def_PhyloCSP_pPred
import Definitions.hex_5f.hex_65.Def_PhyloCSP_TransformationOfF
import Theorems.hex_c3.hex_4c.Thm_PhyloCSP_theorem_7_4

set_option autoImplicit false

open MeasureTheory

namespace PhyloCSP.P77Aux

lemma rel_trans {X Y W : Type} (T : Pattern X) (σ : X ≃ Y) (τ : Y ≃ W) :
    (T.relabel σ).relabel τ = T.relabel (σ.trans τ) := Subtype.ext rfl

lemma comap_comap {X Y W : Type} (T : Pattern X) (f : Y ↪ X) (g : W ↪ Y) :
    (T.comap f).comap g = T.comap (g.trans f) := Subtype.ext rfl

lemma relabel_eq_comap {X Y : Type} (T : Pattern X) (σ : X ≃ Y) :
    T.relabel σ = T.comap σ.symm.toEmbedding := rfl

lemma meas3 (u v w : Z) : Measurable (fun D : Z → Z → Z → Bool => D u v w) :=
  (measurable_pi_apply w).comp ((measurable_pi_apply v).comp (measurable_pi_apply u))

variable {X : Type} [Fintype X] [DecidableEq X]

/-- restriction of a relation along an embedding -/
def restr (x : X ↪ Z) (D : Z → Z → Z → Bool) : X → X → X → Bool :=
  fun a b c => D (x a) (x b) (x c)

lemma measurable_restr (x : X ↪ Z) : Measurable (restr x) :=
  measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun c =>
    meas3 (x a) (x b) (x c)

/-- turn a relation into a pattern, with a default -/
noncomputable def toPat (T0 : Pattern X) (C : X → X → X → Bool) : Pattern X :=
  if h : IsTreeRel C then ⟨C, h⟩ else T0

lemma measurable_toPat (T0 : Pattern X) : Measurable (toPat T0) := measurable_of_countable _

noncomputable def rp (x : X ↪ Z) (T0 : Pattern X) : (Z → Z → Z → Bool) → Pattern X :=
  toPat T0 ∘ restr x

lemma measurable_rp (x : X ↪ Z) (T0 : Pattern X) : Measurable (rp x T0) :=
  (measurable_toPat T0).comp (measurable_restr x)

lemma rp_of_tree (x : X ↪ Z) (T0 : Pattern X) (D : Z → Z → Z → Bool) (hD : IsTreeRel D) :
    (rp x T0 D).1 = restr x D := by
  have : IsTreeRel (restr x D) := hD.comap x
  simp [rp, toPat, this]

variable (μ : Measure (Z → Z → Z → Bool)) [IsProbabilityMeasure μ]

/-- the law of the pattern of `D` on the leaves `x` -/
noncomputable def nu (x : X ↪ Z) (T0 : Pattern X) : PMF (Pattern X) :=
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (measurable_rp x T0).aemeasurable
  (μ.map (rp x T0)).toPMF

lemma nu_toMeasure (x : X ↪ Z) (T0 : Pattern X) : (nu μ x T0).toMeasure = μ.map (rp x T0) := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) (measurable_rp x T0).aemeasurable
  unfold nu; exact Measure.toPMF_toMeasure _

omit [Fintype X] [DecidableEq X] in
lemma toMeasure_map' {Y : Type} [Fintype Y] [DecidableEq Y] (p : PMF (Pattern X))
    [Finite X] (f : Pattern X → Pattern Y) :
    (p.map f).toMeasure = p.toMeasure.map f := by
  ext s hs
  rw [PMF.toMeasure_map_apply _ _ _ (measurable_of_countable f) hs,
    Measure.map_apply (measurable_of_countable f) hs]

lemma nu_apply (x : X ↪ Z) (T0 : Pattern X) (E : Set (Pattern X)) :
    (nu μ x T0).toOuterMeasure E = μ (rp x T0 ⁻¹' E) := by
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure, nu_toMeasure,
    Measure.map_apply (measurable_rp x T0) (Set.to_countable E).measurableSet]

lemma nu_map {Y : Type} [Fintype Y] [DecidableEq Y] (htree : ∀ᵐ D ∂μ, IsTreeRel D)
    (x : X ↪ Z) (T0 : Pattern X) (g : Y ↪ X) (T1 : Pattern Y) :
    (nu μ x T0).map (Pattern.comap g) = nu μ (g.trans x) T1 := by
  rw [← PMF.toMeasure_inj, toMeasure_map', nu_toMeasure,
    nu_toMeasure, Measure.map_map (measurable_of_countable _) (measurable_rp x T0)]
  apply Measure.map_congr
  filter_upwards [htree] with D hD
  apply Subtype.ext
  simp only [Function.comp_apply]
  rw [rp_of_tree _ _ D hD]
  show (fun a b c => (rp x T0 D).1 (g a) (g b) (g c)) = _
  rw [rp_of_tree _ _ D hD]; rfl

lemma extend_emb (k k' : X ↪ Z)
    (hC : ∀ a b c, fraisseRel (k' a) (k' b) (k' c) = fraisseRel (k a) (k b) (k c)) :
    ∃ g ∈ AutF, ∀ t, g (k t) = k' t := by
  classical
  let Y1 : Finset Z := Finset.univ.image k
  let Y2 : Finset Z := Finset.univ.image k'
  have mem1 : ∀ y : ↥Y1, ∃ t, k t = y := fun y => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp y.2; exact ⟨t, ht⟩
  have mem2 : ∀ y : ↥Y2, ∃ t, k' t = y := fun y => by
    obtain ⟨t, _, ht⟩ := Finset.mem_image.mp y.2; exact ⟨t, ht⟩
  let p1 : ↥Y1 → X := fun y => Classical.choose (mem1 y)
  let p2 : ↥Y2 → X := fun y => Classical.choose (mem2 y)
  have hp1 : ∀ y, k (p1 y) = y := fun y => Classical.choose_spec (mem1 y)
  have hp2 : ∀ y, k' (p2 y) = y := fun y => Classical.choose_spec (mem2 y)
  have hp1k : ∀ t (h : k t ∈ Y1), p1 ⟨k t, h⟩ = t := fun t h => k.injective (hp1 _)
  have hp2k : ∀ t (h : k' t ∈ Y2), p2 ⟨k' t, h⟩ = t := fun t h => k'.injective (hp2 _)
  let f : ↥Y1 ≃ ↥Y2 :=
    { toFun := fun y => ⟨k' (p1 y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      invFun := fun y => ⟨k (p2 y), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      left_inv := fun y => by
        apply Subtype.ext; simp only; rw [hp2k, hp1]
      right_inv := fun y => by
        apply Subtype.ext; simp only; rw [hp1k, hp2] }
  have hf : ∀ a b c : ↥Y1, fraisseRel ↑(f a) ↑(f b) ↑(f c) = fraisseRel ↑a ↑b ↑c := by
    intro a b c
    show fraisseRel (k' (p1 a)) (k' (p1 b)) (k' (p1 c)) = fraisseRel ↑a ↑b ↑c
    rw [hC, hp1, hp1, hp1]
  obtain ⟨g, hg, hgy⟩ := theorem_7_4.1.2.2.2.2 Y1 Y2 f hf
  refine ⟨g, hg, fun t => ?_⟩
  have := hgy ⟨k t, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rw [this]; show k' (p1 _) = k' t; rw [hp1k]

lemma nu_inv (hinv : IsAutInvariant μ) (x x' : X ↪ Z)
    (hC : ∀ a b c, fraisseRel (x' a) (x' b) (x' c) = fraisseRel (x a) (x b) (x c))
    (T0 : Pattern X) : nu μ x T0 = nu μ x' T0 := by
  obtain ⟨g, hg, hgx⟩ := extend_emb x x' hC
  have hact : Measurable (actRel g) :=
    measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => measurable_pi_lambda _ fun c =>
      meas3 _ _ _
  rw [← PMF.toMeasure_inj, nu_toMeasure, nu_toMeasure]
  conv_rhs => rw [← hinv g hg]
  rw [Measure.map_map (measurable_rp x' T0) hact]
  congr 1
  funext D
  have hgi : ∀ t, g⁻¹ (x' t) = x t := fun t => by rw [← hgx t]; simp
  show toPat T0 (restr x D) = toPat T0 (restr x' (actRel g D))
  congr 1; funext a b c
  simp only [restr, actRel, hgi]


end PhyloCSP.P77Aux

namespace PhyloCSP.P77Aux

noncomputable def fP {n : ℕ} (P : Pattern (Fin n)) : Fin n ↪ Z :=
  Classical.choose (theorem_7_4.1.2.2.2.1 n P)

lemma fP_spec {n : ℕ} (P : Pattern (Fin n)) :
    ∀ a b c, fraisseRel (fP P a) (fP P b) (fP P c) = P.1 a b c :=
  Classical.choose_spec (theorem_7_4.1.2.2.2.1 n P)

lemma bind_reindex {α β : Type} [Fintype α] [Nonempty α] (e : α ≃ α) (h : α → PMF β) :
    (PMF.uniformOfFintype α).bind (fun a => h (e a)) = (PMF.uniformOfFintype α).bind h := by
  ext b
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, tsum_fintype]
  exact Equiv.sum_comp e (fun a => (Fintype.card α : ENNReal)⁻¹ * h a b)

/-- left translation on permutations -/
def eL {n : ℕ} (ρ0 : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) where
  toFun ρ := ρ0.trans ρ
  invFun ρ := ρ0.symm.trans ρ
  left_inv ρ := by ext; simp
  right_inv ρ := by ext; simp

variable (μ : Measure (Z → Z → Z → Bool)) [IsProbabilityMeasure μ]

noncomputable def term {n : ℕ} (P : Pattern (Fin n)) (ρ : Equiv.Perm (Fin n)) :
    PMF (Pattern (Fin n)) :=
  (nu μ (fP (P.relabel ρ)) (P.relabel ρ)).map (Pattern.relabel ρ.symm)

noncomputable def Ln {n : ℕ} (P : Pattern (Fin n)) : PMF (Pattern (Fin n)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind (term μ P)

lemma term_relabel {n : ℕ} (P : Pattern (Fin n)) (ρ0 ρ : Equiv.Perm (Fin n)) :
    term μ (P.relabel ρ0) ρ = (term μ P (ρ0.trans ρ)).map (Pattern.relabel ρ0) := by
  unfold term
  rw [rel_trans, PMF.map_comp]
  congr 1
  funext Q
  simp only [Function.comp_apply]
  rw [rel_trans]
  congr 1
  ext; simp

lemma Ln_relabel {n : ℕ} (P : Pattern (Fin n)) (ρ0 : Equiv.Perm (Fin n)) :
    Ln μ (P.relabel ρ0) = (Ln μ P).map (Pattern.relabel ρ0) := by
  calc Ln μ (P.relabel ρ0) = (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind
        (fun ρ => (term μ P (ρ0.trans ρ)).map (Pattern.relabel ρ0)) := by
          unfold Ln; congr 1; funext ρ; exact term_relabel μ P ρ0 ρ
    _ = ((PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind
        (fun ρ => term μ P (eL ρ0 ρ))).map (Pattern.relabel ρ0) := (PMF.map_bind _ _ _).symm
    _ = (Ln μ P).map (Pattern.relabel ρ0) := by rw [bind_reindex (eL ρ0) (term μ P)]; rfl

variable {X : Type} [Fintype X] [DecidableEq X]

noncomputable def lawc {n : ℕ} (c : X ≃ Fin n) (T : Pattern X) : PMF (Pattern X) :=
  (Ln μ (T.relabel c)).map (Pattern.relabel c.symm)

lemma lawc_indep {n n' : ℕ} (c : X ≃ Fin n) (c' : X ≃ Fin n') (T : Pattern X) :
    lawc μ c T = lawc μ c' T := by
  have h : n = n' := by
    have := (Fintype.card_congr c).symm.trans (Fintype.card_congr c')
    simpa using this
  subst h
  have hT : T.relabel c' = (T.relabel c).relabel (c.symm.trans c') := by
    rw [rel_trans]; congr 1; ext; simp
  unfold lawc
  rw [hT, Ln_relabel, PMF.map_comp]
  congr 1
  funext Q
  simp only [Function.comp_apply]
  rw [rel_trans]
  congr 1; ext; simp


lemma lawc_relabel {Y : Type} [Fintype Y] [DecidableEq Y] {n : ℕ} (c : X ≃ Fin n)
    (σ : X ≃ Y) (T : Pattern X) :
    lawc μ (σ.symm.trans c) (T.relabel σ) = (lawc μ c T).map (Pattern.relabel σ) := by
  unfold lawc
  rw [rel_trans, PMF.map_comp]
  have h1 : σ.trans (σ.symm.trans c) = c := by ext; simp
  rw [h1]
  congr 1

lemma lawc_guarantee (htree : ∀ᵐ D ∂μ, IsTreeRel D) {n : ℕ} (c : X ≃ Fin n) (T : Pattern X)
    {k : ℕ} (φ : Predicate k) (x : Fin k ↪ X) (hx : T.comap x ∈ canonRelax φ) :
    pPredF μ φ ≤ (lawc μ c T).toOuterMeasure {Q | Q.comap x ∈ φ} := by
  unfold lawc
  rw [PMF.toOuterMeasure_map_apply]
  unfold Ln
  rw [PMF.toOuterMeasure_bind_apply]
  have hterm : ∀ ρ, pPredF μ φ ≤ (term μ (T.relabel c) ρ).toOuterMeasure
      (Pattern.relabel c.symm ⁻¹' {Q | Q.comap x ∈ φ}) := by
    intro ρ
    unfold term
    rw [PMF.toOuterMeasure_map_apply, nu_apply]
    set y := fP ((T.relabel c).relabel ρ)
    let w : Fin k ↪ Z := x.trans ((c.trans ρ).toEmbedding.trans y)
    have hw : relSat fraisseRel w (canonRelax φ) := by
      refine ⟨T.comap x, hx, fun a b d => ?_⟩
      simp only [w, y, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, fP_spec]
      simp [Pattern.comap, Pattern.relabel]
    calc pPredF μ φ ≤ μ {D | relSat D w φ} := by
          unfold pPredF; exact iInf₂_le w hw
      _ ≤ _ := by
          apply measure_mono_ae
          filter_upwards [htree] with D hD hs
          obtain ⟨Q0, hQ0, hQ0eq⟩ := hs
          change (((rp y ((T.relabel c).relabel ρ) D).relabel ρ.symm).relabel c.symm).comap x ∈ φ
          convert hQ0 using 1
          apply Subtype.ext
          funext a b d
          rw [hQ0eq]
          simp only [Pattern.comap, Pattern.relabel, Equiv.symm_symm, Equiv.coe_toEmbedding,
            Function.Embedding.coeFn_mk]
          rw [rp_of_tree _ _ D hD]
          simp [restr, w]
  calc pPredF μ φ = ∑' ρ, (PMF.uniformOfFintype (Equiv.Perm (Fin n))) ρ * pPredF μ φ := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum (fun ρ => by gcongr; exact hterm ρ)

lemma Ln_inv (htree : ∀ᵐ D ∂μ, IsTreeRel D) (hinv : IsAutInvariant μ) {n : ℕ}
    (P : Pattern (Fin n)) : Ln μ P = nu μ (fP P) P := by
  have h : ∀ ρ, term μ P ρ = nu μ (fP P) P := by
    intro ρ
    unfold term
    show (nu μ _ _).map (Pattern.comap ρ.symm.symm.toEmbedding) = _
    rw [nu_map μ htree _ _ _ P]
    apply nu_inv μ hinv
    intro a b d
    simp [Pattern.relabel, Pattern.comap, fP_spec]
  unfold Ln
  rw [show term μ P = fun _ => nu μ (fP P) P from funext h]
  exact PMF.bind_const _ _

lemma lawc_eq (htree : ∀ᵐ D ∂μ, IsTreeRel D) (hinv : IsAutInvariant μ) {n : ℕ}
    (c : X ≃ Fin n) (T : Pattern X) :
    lawc μ c T = nu μ (c.toEmbedding.trans (fP (T.relabel c))) T := by
  unfold lawc
  rw [Ln_inv μ htree hinv]
  show (nu μ _ _).map (Pattern.comap c.symm.symm.toEmbedding) = _
  rw [nu_map μ htree _ _ _ T, Equiv.symm_symm]

lemma lawc_emb (htree : ∀ᵐ D ∂μ, IsTreeRel D) (hinv : IsAutInvariant μ) {n : ℕ}
    (c : X ≃ Fin n) (T : Pattern X) (x : X ↪ Z)
    (hx : ∀ a b d, fraisseRel (x a) (x b) (x d) = T.1 a b d) :
    lawc μ c T = nu μ x T := by
  rw [lawc_eq μ htree hinv]
  apply nu_inv μ hinv
  intro a b d
  rw [hx]
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, fP_spec]
  simp [Pattern.relabel, Pattern.comap]

end PhyloCSP.P77Aux

namespace PhyloCSP.P77Aux

variable (μ : Measure (Z → Z → Z → Bool)) [IsProbabilityMeasure μ]

noncomputable def FF : TreeTransformation where
  law S T := lawc μ (Fintype.equivFin ↥S) T
  equivariant S S' σ T := by
    rw [lawc_indep μ (Fintype.equivFin ↥S') (σ.symm.trans (Fintype.equivFin ↥S)),
      lawc_relabel]

lemma FF_pLang (htree : ∀ᵐ D ∂μ, IsTreeRel D) (L : ConstraintLanguage) :
    pLangF μ L ≤ pLang (FF μ) L :=
  iInf_mono fun i => le_iInf fun S => le_iInf fun T => le_iInf fun x => le_iInf fun hx =>
    lawc_guarantee μ htree _ T _ x hx

lemma FF_consistent (htree : ∀ᵐ D ∂μ, IsTreeRel D) (hinv : IsAutInvariant μ) :
    Consistent (FF μ) := by
  intro S T A hA _
  show (lawc μ _ T).map _ = lawc μ _ _
  rw [lawc_eq μ htree hinv, nu_map μ htree _ _ (inclEmb hA) (T.comap (inclEmb hA))]
  symm
  apply lawc_emb μ htree hinv
  intro a b d
  simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, fP_spec]
  simp [Pattern.relabel, Pattern.comap]

end PhyloCSP.P77Aux

open PhyloCSP PhyloCSP.P77Aux in
theorem solution (μ : Measure (Z → Z → Z → Bool)) (hμ : IsTransformationOfF μ) :
    ∃ F : TreeTransformation, (∀ L : ConstraintLanguage, pLangF μ L ≤ pLang F L) ∧
      (IsAutInvariant μ → Consistent F) := by
  haveI := hμ.1
  exact ⟨FF μ, fun L => FF_pLang μ hμ.2 L, fun hinv => FF_consistent μ hμ.2 hinv⟩
