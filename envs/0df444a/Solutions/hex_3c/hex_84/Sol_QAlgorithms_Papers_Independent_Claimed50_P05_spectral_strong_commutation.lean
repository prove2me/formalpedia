-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Claimed50.P05.spectral_strong_commutation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T05:03:40.845949+00:00
-- url     : https://prove2.me/submissions/00edc642-0879-4a51-aea7-2332a1dcca44
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_f3.hex_ef.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_spectral_general
import Theorems.hex_49.hex_aa.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_coordinate_uniqueness
import Theorems.hex_0d.hex_59.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_unitary_transport
import Theorems.hex_53.hex_ba.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_pushforward
import Theorems.hex_3d.hex_15.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_pvm_uniqueness
import Theorems.hex_d3.hex_b1.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_further_properties
import Theorems.hex_d2.hex_38.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_first_properties
import Theorems.hex_b6.hex_2f.Thm_QAlgorithms_Papers_Independent_Claimed50_P05_calculus_regularization

noncomputable section

attribute [local instance] Classical.propDecidable

open Set Filter MeasureTheory
open scoped Topology ENNReal InnerProductSpace
open WithLp (toLp ofLp)

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace QAlgorithms.Papers.Independent.Claimed50.P05

variable {k : Type*} [RCLike k]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace k H] [CompleteSpace H]
variable {X : Type*} [MeasurableSpace X]

local notation "End" => H →L[k] H

private theorem graph_eq_iff {T U : End} : boundedGraph T = boundedGraph U ↔ T = U := by
  constructor
  · intro h
    ext x
    have he : (x, T x) ∈ boundedGraph T := rfl
    rw [h] at he
    exact he
  · rintro rfl
    rfl

private theorem mul_bounded (T U : End) :
    mul (boundedGraph T) (boundedGraph U) = boundedGraph (T * U) := by
  ext ⟨x, y⟩
  change (∃ z, z = U x ∧ y = T z) ↔ y = T (U x)
  simp

private theorem commute_bounded {T U : End} :
    mul (boundedGraph T) (boundedGraph U) = mul (boundedGraph U) (boundedGraph T) ↔ Commute T U := by
  rw [mul_bounded, mul_bounded, graph_eq_iff]
  rfl

private theorem graph_adjoint_bounded (T : End) :
    graphAdjoint (k := k) (boundedGraph T) = boundedGraph (star T) := by
  ext ⟨x, y⟩
  change (∀ v w, w = T v → inner k v y = inner k w x) ↔ y = T.adjoint x
  constructor
  · intro h
    exact ext_inner_left k fun v => (h v (T v) rfl).trans (T.adjoint_inner_right v x).symm
  · rintro rfl v w rfl
    exact T.adjoint_inner_right v x

private theorem bounded_value (T : End) (x : H) : value (boundedGraph T) x = T x := by
  rw [value, dif_pos (show ∃ y, (x, y) ∈ boundedGraph T from ⟨T x, rfl⟩)]
  exact Classical.choose_spec (show ∃ y, (x, y) ∈ boundedGraph T from ⟨T x, rfl⟩)

private abbrev Double (H : Type*) := WithLp 2 (H × H)

private def diagonalRel (A : Relation H) : Relation (Double H) :=
  {p | (p.1.ofLp.1, p.2.ofLp.1) ∈ A ∧ (p.1.ofLp.2, p.2.ofLp.2) ∈ A}

private def diagonalMap (T : End) : Double H →L[k] Double H :=
  let e := WithLp.prodContinuousLinearEquiv 2 k H H
  e.symm.toContinuousLinearMap.comp ((T.prodMap T).comp e.toContinuousLinearMap)

private theorem diagonalMap_apply (T : End) (x : Double H) :
    diagonalMap T x = toLp 2 (T x.ofLp.1, T x.ofLp.2) := rfl

private theorem diagonal_bounded (T : End) :
    diagonalRel (boundedGraph T) = boundedGraph (diagonalMap T) := by
  ext ⟨x,y⟩
  change (y.ofLp.1 = T x.ofLp.1 ∧ y.ofLp.2 = T x.ofLp.2) ↔ y = diagonalMap T x
  rw [diagonalMap_apply, ← (WithLp.ofLp_injective 2).eq_iff]
  simpa only [WithLp.ofLp_toLp] using (Prod.ext_iff (x := y.ofLp) (y := (T x.ofLp.1, T x.ofLp.2))).symm

private theorem diagonal_domain (A : Relation H) (x : Double H) :
    x ∈ graphDomain (diagonalRel A) ↔ x.ofLp.1 ∈ graphDomain A ∧ x.ofLp.2 ∈ graphDomain A := by
  constructor
  · rintro ⟨y, h₁, h₂⟩
    exact ⟨⟨y.ofLp.1, h₁⟩, ⟨y.ofLp.2, h₂⟩⟩
  · rintro ⟨⟨y₁, h₁⟩, ⟨y₂, h₂⟩⟩
    exact ⟨toLp 2 (y₁, y₂), h₁, h₂⟩

private theorem diagonal_mul (A B : Relation H) :
    mul (diagonalRel A) (diagonalRel B) = diagonalRel (mul A B) := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨z, ⟨b₁, b₂⟩, a₁, a₂⟩
    exact ⟨⟨z.ofLp.1, b₁, a₁⟩, ⟨z.ofLp.2, b₂, a₂⟩⟩
  · rintro ⟨⟨z₁, b₁, a₁⟩, ⟨z₂, b₂, a₂⟩⟩
    exact ⟨toLp 2 (z₁, z₂), ⟨b₁, b₂⟩, a₁, a₂⟩

private theorem diagonal_closed {A : Relation H} (hA : ClosedOperator (k := k) A) :
    ClosedOperator (k := k) (diagonalRel A) := by
  obtain ⟨_, hcl, h0, hadd, hsmul, hfun⟩ := hA
  refine ⟨inferInstance, ?_, ⟨h0,h0⟩, ?_, ?_, ?_⟩
  · let e := WithLp.prodContinuousLinearEquiv 2 k H H
    refine (hcl.preimage ?_).inter (hcl.preimage ?_)
    · exact (continuous_fst.comp (e.continuous.comp continuous_fst)).prodMk
        (continuous_fst.comp (e.continuous.comp continuous_snd))
    · exact (continuous_snd.comp (e.continuous.comp continuous_fst)).prodMk
        (continuous_snd.comp (e.continuous.comp continuous_snd))
  · rintro x y x' y' ⟨h₁,h₂⟩ ⟨h₁',h₂'⟩
    exact ⟨hadd _ _ _ _ h₁ h₁', hadd _ _ _ _ h₂ h₂'⟩
  · rintro c x y ⟨h₁,h₂⟩
    exact ⟨hsmul c _ _ h₁, hsmul c _ _ h₂⟩
  · rintro x y z ⟨h₁,h₂⟩ ⟨h₁',h₂'⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext (hfun _ _ _ h₁ h₁') (hfun _ _ _ h₂ h₂')

private theorem adjoint_diagonal (T : End) : star (diagonalMap T) = diagonalMap (star T) := by
  ext x : 1
  apply ext_inner_right k
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  simp only [WithLp.prod_inner_apply, diagonalMap_apply, WithLp.ofLp_toLp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

private theorem diagonal_calculus {F : Symbol X k → Relation H} (hF : Calculus F) :
    Calculus (fun f => diagonalRel (F f)) := by
  refine ⟨fun f => diagonal_closed (hF.1 f), ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change diagonalRel (F (constant 1)) = identity
    rw [hF.2.1.1]
    ext ⟨x,y⟩
    change (y.ofLp.1 = x.ofLp.1 ∧ y.ofLp.2 = x.ofLp.2) ↔ y = x
    exact Prod.ext_iff.symm.trans (WithLp.ofLp_injective 2).eq_iff
  · rintro f g ⟨x,y⟩ ⟨u,v,⟨h₁,h₂⟩,⟨h₁',h₂'⟩,e⟩
    change y = u + v at e
    subst y
    exact ⟨hF.2.1.2.1 f g ⟨_, _, h₁, h₁', rfl⟩,
      hF.2.1.2.1 f g ⟨_, _, h₂, h₂', rfl⟩⟩
  · intro c f p
    rintro ⟨y,⟨h₁,h₂⟩,e⟩
    exact ⟨hF.2.1.2.2.1 c f ⟨_, h₁, congrArg (fun q : Double H => q.ofLp.1) e⟩,
      hF.2.1.2.2.1 c f ⟨_, h₂, congrArg (fun q : Double H => q.ofLp.2) e⟩⟩
  · intro f g
    simp only [diagonal_mul]
    rintro p ⟨h₁,h₂⟩
    exact ⟨hF.2.1.2.2.2.1 f g h₁, hF.2.1.2.2.2.1 f g h₂⟩
  · intro f g
    ext x
    simp only [diagonal_mul, diagonal_domain, hF.2.1.2.2.2.2, Set.mem_inter_iff]
    tauto
  · intro f hf
    obtain ⟨⟨T,hT⟩, hadj⟩ := hF.2.2.1 f hf
    change BoundedOperator (k := k) (diagonalRel (F f)) ∧
      graphAdjoint (k := k) (diagonalRel (F f)) = diagonalRel (F (starSymbol f))
    rw [← hadj,hT,diagonal_bounded,graph_adjoint_bounded,graph_adjoint_bounded,
      adjoint_diagonal,diagonal_bounded]
    exact ⟨⟨_,rfl⟩,rfl⟩
  · intro fs f hbp
    obtain ⟨hn, hf, ht⟩ := hF.2.2.2 fs f hbp
    choose Ts hTs using hn
    obtain ⟨T,hT⟩ := hf
    refine ⟨fun n => ⟨diagonalMap (Ts n), (congrArg diagonalRel (hTs n)).trans (diagonal_bounded _)⟩,
      ⟨diagonalMap T,(congrArg diagonalRel hT).trans (diagonal_bounded _)⟩, ?_⟩
    intro x y
    have hvalue (g : Symbol X k) (U : End) (hU : F g = boundedGraph U) (z : Double H) :
        value (diagonalRel (F g)) z = toLp 2 (value (F g) z.ofLp.1, value (F g) z.ofLp.2) := by
      rw [hU, diagonal_bounded]
      simp only [bounded_value, diagonalMap_apply]
    simpa only [hvalue _ _ (hTs _) _, hvalue _ _ hT _, WithLp.prod_inner_apply, WithLp.ofLp_toLp] using
      (ht x.ofLp.1 y.ofLp.1).add (ht x.ofLp.2 y.ofLp.2)

private theorem commute_both_of_calculus {F : Symbol X k → Relation H} (hF : Calculus F)
    {f : Symbol X k} (hf : BoundedSymbol f) {U T : End}
    (hU : F f = boundedGraph U) (hc : Commute T U) : Commute T (star U) := by
  have hAdj : F (starSymbol f) = boundedGraph (star U) := by
    rw [← (hF.2.2.1 f hf).2, hU, graph_adjoint_bounded]
  obtain hr | hi := RCLike.I_eq_zero_or_im_I_eq_one (K := k)
  · have hsym : starSymbol f = f := by
      apply Subtype.ext
      funext x
      exact RCLike.conj_eq_iff_im.mpr (RCLike.im_eq_zero hr _)
    rw [hsym, hU] at hAdj
    rwa [← graph_eq_iff.mp hAdj]
  · have hn : IsStarNormal U := by
      have hn := (calculus_further_properties F hF).2.2.2.1 f |>.1.2.2
      rw [← (hF.2.2.1 f hf).2] at hAdj
      rw [hAdj, hU] at hn
      exact ⟨commute_bounded.mp hn⟩
    let e := (RCLike.complexRingEquiv hi).symm
    have he (z : ℂ) : ‖e z‖ = ‖z‖ := (RCLike.complexLinearIsometryEquiv hi).symm.norm_map z
    letI : NormedAlgebra ℂ End :=
      { Algebra.compHom End e.toRingHom with
        norm_smul_le := fun z V => by
          change ‖e z • V‖ ≤ ‖z‖ * ‖V‖
          rw [norm_smul, he] }
    letI : StarModule ℂ End := ⟨fun z V => by
      change star (e z • V) = e (star z) • star V
      have hstar : star (e z) = e (star z) := by
        simp [e, RCLike.star_def, Complex.star_def, RCLike.conj_I, RCLike.conj_ofReal, mul_neg]
      rw [star_smul, hstar]⟩
    letI : CStarAlgebra End := {}
    exact hn.commute_star_right hc

private def graphSubmodule (T : End) : Submodule k (Double H) :=
  let e := WithLp.prodContinuousLinearEquiv 2 k H H
  ((ContinuousLinearMap.snd k H H - T.comp (ContinuousLinearMap.fst k H H)).comp
    e.toContinuousLinearMap).ker

private theorem graphSubmodule_closed (T : End) : IsClosed (graphSubmodule T : Set (Double H)) :=
  ContinuousLinearMap.isClosed_ker _

private theorem mem_graphSubmodule (T : End) (x : Double H) :
    x ∈ graphSubmodule T ↔ x.ofLp.2 = T x.ofLp.1 := by
  change x.ofLp.2 - T x.ofLp.1 = 0 ↔ _
  exact sub_eq_zero

private theorem diagonal_preserves_graph {T U : End} (h : Commute T U) {x : Double H}
    (hx : x ∈ graphSubmodule T) : diagonalMap U x ∈ graphSubmodule T := by
  rw [mem_graphSubmodule] at hx ⊢
  change U x.ofLp.2 = T (U x.ofLp.1)
  rw [hx]
  exact (DFunLike.congr_fun h.eq x.ofLp.1).symm

private theorem reflection_commutes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace k E]
    [CompleteSpace E] (S : Submodule k E) [S.HasOrthogonalProjection] (U : E →L[k] E)
    (hU : ∀ x ∈ S, U x ∈ S) (hU' : ∀ x ∈ S, (star U) x ∈ S) (x : E) :
    S.reflection (U x) = U (S.reflection x) := by
  have haux : U (S.starProjection x) = S.starProjection (U x) := by
    symm
    apply S.eq_starProjection_of_mem_orthogonal (hU _ (S.starProjection_apply_mem x))
    rw [← map_sub, Submodule.mem_orthogonal]
    intro u hu
    rw [← U.adjoint_inner_left]
    exact (S.mem_orthogonal _).mp (S.sub_starProjection_mem_orthogonal x) _ (hU' _ hu)
  rw [Submodule.reflection_apply, Submodule.reflection_apply, map_sub, map_nsmul, haux]

private theorem transport_diagonal_agrees {T U : End}
    [(graphSubmodule T).HasOrthogonalProjection] (hU : Commute T U) (hU' : Commute T (star U)) :
    unitaryGraphTransport (graphSubmodule T).reflection (diagonalRel (boundedGraph U)) =
      diagonalRel (boundedGraph U) := by
  rw [diagonal_bounded]
  ext ⟨x,y⟩
  change (graphSubmodule T).reflection.symm y = diagonalMap U ((graphSubmodule T).reflection.symm x) ↔
    y = diagonalMap U x
  rw [Submodule.reflection_symm]
  have he := reflection_commutes (graphSubmodule T) (diagonalMap U)
    (fun _ => diagonal_preserves_graph hU) (by
      rw [adjoint_diagonal]
      exact fun _ => diagonal_preserves_graph hU') x
  rw [← he, (graphSubmodule T).reflection.injective.eq_iff]

private theorem commute_of_transport_diagonal {T U : End}
    [(graphSubmodule T).HasOrthogonalProjection]
    (h : unitaryGraphTransport (graphSubmodule T).reflection (diagonalRel (boundedGraph U)) =
      diagonalRel (boundedGraph U)) : Commute T U := by
  apply ContinuousLinearMap.ext
  intro x
  let w := toLp 2 (x, T x)
  have hw : w ∈ graphSubmodule T := (mem_graphSubmodule T w).mpr rfl
  have he : (graphSubmodule T).reflection.symm w = w :=
    by rw [Submodule.reflection_symm, Submodule.reflection_mem_subspace_eq_self hw]
  rw [diagonal_bounded] at h
  have hmem : (w, diagonalMap U w) ∈ boundedGraph (diagonalMap U) := rfl
  rw [← h] at hmem
  change (graphSubmodule T).reflection.symm (diagonalMap U w) =
    diagonalMap U ((graphSubmodule T).reflection.symm w) at hmem
  rw [he, Submodule.reflection_symm] at hmem
  exact ((mem_graphSubmodule T _).mp ((Submodule.reflection_eq_self_iff _).mp hmem)).symm

private theorem commute_for_calculus_tests {F : Symbol X k → Relation H} (hF : Calculus F)
    (Q : Set (Symbol X k)) (hQ : ∀ f ∈ Q, BoundedSymbol f)
    (hdet : ∀ (F' G' : Symbol X k → Relation (Double H)), Calculus F' → Calculus G' →
      (∀ f ∈ Q, F' f = G' f) → F' = G')
    (T : End) (hT : ∀ f ∈ Q, mul (boundedGraph T) (F f) = mul (F f) (boundedGraph T))
    (f : Symbol X k) {U : End} (hU : F f = boundedGraph U) : Commute T U := by
  letI : CompleteSpace (graphSubmodule T) := (graphSubmodule_closed T).completeSpace_coe
  let F' := fun g => diagonalRel (F g)
  let G' := fun g => unitaryGraphTransport (graphSubmodule T).reflection (F' g)
  have hF' : Calculus F' := diagonal_calculus hF
  have hG' : Calculus G' := calculus_unitary_transport F' hF' (graphSubmodule T).reflection
  have hFG : F' = G' := hdet F' G' hF' hG' (by
    intro g hg
    obtain ⟨V,hV⟩ := (hF.2.2.1 g (hQ _ hg)).1
    have hc := hT g hg
    rw [hV, commute_bounded] at hc
    change diagonalRel (F g) = unitaryGraphTransport _ (diagonalRel (F g))
    rw [hV, transport_diagonal_agrees hc (commute_both_of_calculus hF (hQ _ hg) hV hc)])
  have he : unitaryGraphTransport (graphSubmodule T).reflection (diagonalRel (F f)) =
      diagonalRel (F f) := congrFun hFG.symm f
  rw [hU] at he
  exact commute_of_transport_diagonal he

private theorem graph_intertwines_of_bounded_commutation {F : Symbol X k → Relation H}
    (hF : Calculus F) (T : End)
    (hT : ∀ f, BoundedSymbol f → mul (boundedGraph T) (F f) = mul (F f) (boundedGraph T))
    (f : Symbol X k) : mul (boundedGraph T) (F f) ⊆ mul (F f) (boundedGraph T) := by
  have hreg := calculus_regularization F hF f
  obtain ⟨R,hR⟩ := hreg.2.2.1
  obtain ⟨S,hS⟩ := hreg.2.2.2.1
  have hr := hT _ hreg.1
  have hs := hT _ hreg.2.1
  rw [hR, commute_bounded] at hr
  rw [hS, commute_bounded] at hs
  have hm (x y : H) : (x,y) ∈ F f ↔ S x = R y := by
    rw [hreg.2.2.2.2.2.2 x y, hR, hS]
    change (∃ z, z = S x ∧ z = R y) ↔ _
    simp
  rintro ⟨x,z⟩ ⟨y,hy,hz⟩
  change z = T y at hz
  subst z
  refine ⟨T x, rfl, (hm _ _).mpr ?_⟩
  have hr' : T (R y) = R (T y) := DFunLike.congr_fun hr.eq y
  have hs' : T (S x) = S (T x) := DFunLike.congr_fun hs.eq x
  rw [← hs', (hm _ _).mp hy, hr']

private theorem bounded_commutation_of_tests {F : Symbol X k → Relation H} (hF : Calculus F)
    (Q : Set (Symbol X k)) (hQ : ∀ f ∈ Q, BoundedSymbol f)
    (hdet : ∀ (F' G' : Symbol X k → Relation (Double H)), Calculus F' → Calculus G' →
      (∀ f ∈ Q, F' f = G' f) → F' = G')
    (T : End) (hT : ∀ f ∈ Q, mul (boundedGraph T) (F f) = mul (F f) (boundedGraph T))
    (f : Symbol X k) (hf : BoundedOperator (k := k) (F f)) :
    mul (boundedGraph T) (F f) = mul (F f) (boundedGraph T) := by
  obtain ⟨U,hU⟩ := hf
  rw [hU, commute_bounded]
  exact commute_for_calculus_tests hF Q hQ hdet T hT f hU

private theorem intertwines_of_tests {F : Symbol X k → Relation H} (hF : Calculus F)
    (Q : Set (Symbol X k)) (hQ : ∀ f ∈ Q, BoundedSymbol f)
    (hdet : ∀ (F' G' : Symbol X k → Relation (Double H)), Calculus F' → Calculus G' →
      (∀ f ∈ Q, F' f = G' f) → F' = G')
    (T : End) (hT : ∀ f ∈ Q, mul (boundedGraph T) (F f) = mul (F f) (boundedGraph T))
    (f : Symbol X k) : mul (boundedGraph T) (F f) ⊆ mul (F f) (boundedGraph T) :=
  graph_intertwines_of_bounded_commutation hF T
    (fun g hg => bounded_commutation_of_tests hF Q hQ hdet T hT g (hF.2.2.1 g hg).1) f

private theorem unique_of_coordinate_tests {d : ℕ} (tests : Fin d → Symbol k k)
    (hp : Continuous fun z => fun j => (tests j).val z)
    (hq : Function.Injective fun z => fun j => (tests j).val z)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace k E] [CompleteSpace E]
    (F G : Symbol k k → Relation E) (hF : Calculus F) (hG : Calculus G)
    (heq : ∀ j, F (tests j) = G (tests j)) : F = G := by
  let S : Set (Fin d → k) := Set.univ
  let q : k → S := fun z => ⟨fun j => (tests j).val z, Set.mem_univ _⟩
  have hme : MeasurableEmbedding q := (hp.subtype_mk _).measurableEmbedding
    (fun _ _ h => hq (congrArg Subtype.val h))
  have hcoords (j : Fin d) : compose (restrictedCoordinate S j) q hme.measurable = tests j := rfl
  have hfg : push F q hme.measurable = push G q hme.measurable :=
    (calculus_coordinate_uniqueness S _ _ (calculus_pushforward F hF q hme.measurable)
      (calculus_pushforward G hG q hme.measurable)).1 (by
        intro j
        simpa only [push, hcoords] using heq j)
  funext f
  let g : Symbol S k := ⟨Function.extend q f.val (fun _ => 0),
    hme.measurable_extend f.property measurable_const⟩
  have hg : compose g q hme.measurable = f :=
    Subtype.ext (Function.extend_comp hme.injective f.val (fun _ => 0))
  simpa only [push, hg] using congrFun hfg g

private def identitySymbol : Symbol k k := scalarIdentity
private def tSymbol : Symbol k k := quadraticRegularizer identitySymbol
private def sSymbol : Symbol k k := times identitySymbol tSymbol
private def zSymbol : Symbol k k :=
  ⟨fun z => z / (Real.sqrt (1 + ‖z‖ ^ 2) : k), by fun_prop⟩

private theorem t_pos (z : k) : 0 < (1 + ‖z‖ ^ 2 : ℝ)⁻¹ := by positivity

private theorem t_apply (z : k) : (tSymbol : Symbol k k).val z =
    RCLike.ofReal ((1 + ‖z‖ ^ 2 : ℝ)⁻¹) := (RCLike.ofReal_inv _).symm

private theorem t_ne_zero (z : k) : (tSymbol : Symbol k k).val z ≠ 0 := by
  rw [t_apply, RCLike.ofReal_ne_zero]
  exact (t_pos z).ne'

private theorem t_bounded : BoundedSymbol (tSymbol : Symbol k k) := by
  refine ⟨1,fun z => ?_⟩
  rw [t_apply, RCLike.norm_ofReal, abs_of_pos (t_pos z), inv_le_one₀ (by positivity)]
  linarith [sq_nonneg ‖z‖]

private theorem s_bounded : BoundedSymbol (sSymbol : Symbol k k) := by
  refine ⟨1,fun z => ?_⟩
  change ‖z * tSymbol.val z‖ ≤ 1
  rw [t_apply, norm_mul, RCLike.norm_ofReal, abs_of_pos (t_pos z), ← div_eq_mul_inv,
    div_le_one (by positivity)]
  nlinarith [sq_nonneg (‖z‖ - 1 / 2)]

private theorem z_bounded : BoundedSymbol (zSymbol : Symbol k k) := by
  refine ⟨1,fun z => ?_⟩
  change ‖z / ((↑(Real.sqrt (1 + ‖z‖ ^ 2)) : k))‖ ≤ 1
  rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), div_le_one (by positivity)]
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + ‖z‖ ^ 2 by positivity), Real.sqrt_nonneg (1 + ‖z‖ ^ 2)]

private theorem indicator_bounded (A : Set X) (hA : MeasurableSet A) :
    BoundedSymbol (indicator A hA : Symbol X k) := by
  refine ⟨1,fun x => ?_⟩
  by_cases hx : x ∈ A <;> simp [indicator, hx]

private theorem z_continuous : Continuous (zSymbol : Symbol k k).val := by
  change Continuous (fun z : k => z / ((↑(Real.sqrt (1 + ‖z‖ ^ 2)) : k)))
  apply continuous_id.div (by fun_prop)
  intro z
  exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity : 0 < 1 + ‖z‖ ^ 2)

private theorem z_injective : Function.Injective (zSymbol : Symbol k k).val := by
  intro x y h
  let a := Real.sqrt (1 + ‖x‖ ^ 2)
  let b := Real.sqrt (1 + ‖y‖ ^ 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have ha2 : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  change x / (a : k) = y / (b : k) at h
  have hnorm : ‖x‖ / a = ‖y‖ / b := by
    simpa only [norm_div, RCLike.norm_ofReal, abs_of_pos ha, abs_of_pos hb] using congrArg norm h
  have hproducts : ‖x‖ * b = ‖y‖ * a := (div_eq_div_iff ha.ne' hb.ne').mp hnorm
  have hsq := congrArg (fun r : ℝ => r ^ 2) hproducts
  simp only [mul_pow, ha2, hb2] at hsq
  have hab : a = b := by nlinarith [sq_nonneg (a - b)]
  rw [hab] at h
  exact (div_left_inj' (by exact_mod_cast hb.ne' : (b : k) ≠ 0)).mp h

private def tsTests : Fin 2 → Symbol k k := ![tSymbol, sSymbol]
private def zTests : Fin 1 → Symbol k k := ![zSymbol]

private theorem ts_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace k E] [CompleteSpace E]
    (F G : Symbol k k → Relation E) (hF : Calculus F) (hG : Calculus G)
    (heq : ∀ f ∈ Set.range tsTests, F f = G f) : F = G := by
  apply unique_of_coordinate_tests tsTests _ _ F G hF hG (fun j => heq _ ⟨j,rfl⟩)
  · apply continuous_pi
    intro j
    fin_cases j
    · change Continuous (fun z : k => tSymbol.val z)
      simp_rw [t_apply]
      exact RCLike.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) (fun z => by positivity))
    · change Continuous (fun z : k => z * tSymbol.val z)
      simp_rw [t_apply]
      exact continuous_id.mul (RCLike.continuous_ofReal.comp
        (Continuous.inv₀ (by fun_prop) (fun z => by positivity)))
  · intro x y h
    have ht : tSymbol.val x = tSymbol.val y := congrFun h 0
    have hs : x * tSymbol.val x = y * tSymbol.val y := congrFun h 1
    rw [← ht] at hs
    exact mul_right_cancel₀ (t_ne_zero x) hs

private theorem ts_test_bounded (f : Symbol k k) (hf : f ∈ Set.range tsTests) : BoundedSymbol f := by
  obtain ⟨j, rfl⟩ := hf
  fin_cases j
  · exact t_bounded
  · exact s_bounded

private theorem z_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace k E] [CompleteSpace E]
    (F G : Symbol k k → Relation E) (hF : Calculus F) (hG : Calculus G)
    (heq : ∀ f ∈ ({zSymbol} : Set (Symbol k k)), F f = G f) : F = G := by
  apply unique_of_coordinate_tests zTests _ _ F G hF hG _
  · apply continuous_pi
    intro j
    fin_cases j
    exact z_continuous
  · intro x y h
    exact z_injective (congrFun h 0)
  · intro j
    fin_cases j
    exact heq _ (Set.mem_singleton _)

private def indicatorTests : Set (Symbol X k) := {f | ∃ (A : Set X) (hA : MeasurableSet A), indicator A hA = f}

private theorem indicator_test_bounded (f : Symbol X k) (hf : f ∈ indicatorTests) : BoundedSymbol f := by
  obtain ⟨A,hA,rfl⟩ := hf
  exact indicator_bounded A hA

private theorem indicator_unique (F G : Symbol X k → Relation (Double H)) (hF : Calculus F) (hG : Calculus G)
    (heq : ∀ f ∈ indicatorTests, F f = G f) : F = G :=
  calculus_pvm_uniqueness F G hF hG (fun A hA => heq _ ⟨A,hA,rfl⟩)

private theorem add_graph_comm (A B : Relation H) : add A B = add B A := by
  ext ⟨x,y⟩
  change (∃ a b, (x,a) ∈ A ∧ (x,b) ∈ B ∧ y = a + b) ↔
    ∃ b a, (x,b) ∈ B ∧ (x,a) ∈ A ∧ y = b + a
  constructor <;> rintro ⟨a,b,ha,hb,e⟩ <;> exact ⟨b,a,hb,ha,e.trans (add_comm _ _)⟩

private theorem canonical_symbols {A : Relation H} {F : Symbol k k → Relation H}
    (hF : CalculusFor A F) : transformT (k := k) A = F tSymbol ∧ transformS (k := k) A = F sSymbol := by
  have hfirst := calculus_first_properties F hF.1
  have hAx : F identitySymbol = A := hF.2
  have hAprod : mul (graphAdjoint (k := k) (F identitySymbol)) (F identitySymbol) =
      F (times (absolute identitySymbol) (absolute identitySymbol)) := by
    rw [(calculus_further_properties F hF.1).2.2.1]
    exact (calculus_further_properties F hF.1).2.2.2.1 identitySymbol |>.2
  let p : Symbol k k := plus (times (absolute identitySymbol) (absolute identitySymbol)) (constant 1)
  have hpos (z : k) : p.val z = (RCLike.ofReal (1 + ‖z‖ ^ 2) : k) := by
    change (↑‖z‖ : k) * ↑‖z‖ + 1 = (RCLike.ofReal (1 + ‖z‖ ^ 2) : k)
    simp only [RCLike.ofReal_add, RCLike.ofReal_one, RCLike.ofReal_pow]
    ring
  have hp : ∀ z, p.val z ≠ 0 := fun z => by rw [hpos]; exact_mod_cast (by positivity : 0 < 1 + ‖z‖ ^ 2).ne'
  have hrec : reciprocal p = tSymbol := by
    apply Subtype.ext
    funext z
    change (p.val z)⁻¹ = tSymbol.val z
    rw [hpos, t_apply, RCLike.ofReal_inv]
  have hone : BoundedSymbol (constant (X := k) (1 : k)) := ⟨1, fun _ => by simp [constant]⟩
  have hadd : add (F (times (absolute identitySymbol) (absolute identitySymbol))) identity = F p := by
    rw [← hF.1.2.1.1]
    exact (hfirst.2.1 _ _ (hF.1.2.2.1 _ hone).1).1
  have ht : transformT (k := k) A = F tSymbol := by
    rw [transformT, ← hAx, hAprod, add_graph_comm, hadd, (hfirst.2.2.1 p hp).2, hrec]
  exact ⟨ht, by
    rw [transformS,ht,← hAx]
    exact (hfirst.2.1 _ _ (hF.1.2.2.1 _ t_bounded).1).2.1⟩

private theorem same_calculus_commutes {F : Symbol X k → Relation H} (hF : Calculus F)
    {f g : Symbol X k} (hf : BoundedSymbol f) (hg : BoundedSymbol g) :
    mul (F f) (F g) = mul (F g) (F f) := by
  have h := (calculus_first_properties F hF).2.1
  exact le_antisymm (h g f (hF.2.2.1 _ hf).1).2.2 (h f g (hF.2.2.1 _ hg).1).2.2

private theorem strongly_commute_iff_ts {A B : Relation H} {F G : Symbol k k → Relation H}
    (hF : CalculusFor A F) (hG : CalculusFor B G) :
    StronglyCommute (k := k) A B ↔
    ∀ f ∈ Set.range tsTests, ∀ g ∈ Set.range tsTests, mul (F f) (G g) = mul (G g) (F f) := by
  obtain ⟨hT1,hS1⟩ := canonical_symbols hF
  obtain ⟨hT2,hS2⟩ := canonical_symbols hG
  have ht : tSymbol ∈ Set.range (tsTests : Fin 2 → Symbol k k) := ⟨0,rfl⟩
  have hs : sSymbol ∈ Set.range (tsTests : Fin 2 → Symbol k k) := ⟨1,rfl⟩
  have hmem (f : Symbol k k) : f ∈ Set.range tsTests ↔ f = tSymbol ∨ f = sSymbol := by
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j
      · exact .inl rfl
      · exact .inr rfl
    · rintro (rfl | rfl)
      · exact ht
      · exact hs
  have hPair : ∀ f ∈ Set.range tsTests, ∀ g ∈ Set.range tsTests,
      mul (F f) (F g) = mul (F g) (F f) := fun f hf g hg =>
    same_calculus_commutes hF.1 (ts_test_bounded f hf) (ts_test_bounded g hg)
  have hPair' : ∀ f ∈ Set.range tsTests, ∀ g ∈ Set.range tsTests,
      mul (G f) (G g) = mul (G g) (G f) := fun f hf g hg =>
    same_calculus_commutes hG.1 (ts_test_bounded f hf) (ts_test_bounded g hg)
  unfold StronglyCommute
  rw [hT1,hS1,hT2,hS2]
  simp only [List.mem_cons, List.not_mem_nil, or_false, hmem]
  constructor
  · intro h f hf g hg
    apply h
    · rcases hf with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · rcases hg with rfl | rfl
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr rfl))
  · intro h C hC D hD
    have hhTT := h _ (.inl rfl) _ (.inl rfl)
    have hhTS := h _ (.inl rfl) _ (.inr rfl)
    have hhST := h _ (.inr rfl) _ (.inl rfl)
    have hhSS := h _ (.inr rfl) _ (.inr rfl)
    rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl
    all_goals
      first
      | rfl
      | exact hhTT
      | exact hhTT.symm
      | exact hhTS
      | exact hhTS.symm
      | exact hhST
      | exact hhST.symm
      | exact hhSS
      | exact hhSS.symm
      | exact hPair _ ht _ hs
      | exact hPair _ hs _ ht
      | exact hPair' _ ht _ hs
      | exact hPair' _ hs _ ht

private abbrev InclusionPair (A B : Relation H) : Prop :=
    (BoundedOperator (k := k) A → mul A B ⊆ mul B A) ∧
    (BoundedOperator (k := k) B → mul B A ⊆ mul A B)

private theorem inclusion_of_cross_tests {F G : Symbol X k → Relation H} (hF : Calculus F) (hG : Calculus G)
    (Q : Set (Symbol X k)) (hQ : ∀ f ∈ Q, BoundedSymbol f)
    (hdet : ∀ (F' G' : Symbol X k → Relation (Double H)), Calculus F' → Calculus G' →
      (∀ f ∈ Q, F' f = G' f) → F' = G')
    (hc : ∀ f ∈ Q, ∀ g ∈ Q, mul (F f) (G g) = mul (G g) (F f))
    (f g : Symbol X k) : InclusionPair (k := k) (F f) (G g) := by
  have htests (u : Symbol X k) (hu : u ∈ Q) (a : Symbol X k)
      (ha : BoundedOperator (k := k) (F a)) : mul (F a) (G u) = mul (G u) (F a) := by
    obtain ⟨T,hT⟩ := (hG.2.2.1 u (hQ _ hu)).1
    have hcT (b : Symbol X k) (hb : b ∈ Q) : mul (boundedGraph T) (F b) = mul (F b) (boundedGraph T) := by
      rw [← hT]
      exact (hc b hb u hu).symm
    rw [hT]
    exact (bounded_commutation_of_tests hF Q hQ hdet T hcT a ha).symm
  have htests' (u : Symbol X k) (hu : u ∈ Q) (a : Symbol X k)
      (ha : BoundedOperator (k := k) (G a)) : mul (G a) (F u) = mul (F u) (G a) := by
    obtain ⟨T,hT⟩ := (hF.2.2.1 u (hQ _ hu)).1
    have hcT (b : Symbol X k) (hb : b ∈ Q) : mul (boundedGraph T) (G b) = mul (G b) (boundedGraph T) := by
      rw [← hT]
      exact hc u hu b hb
    rw [hT]
    exact (bounded_commutation_of_tests hG Q hQ hdet T hcT a ha).symm
  constructor
  · rintro ⟨T,hT⟩
    have hcT (u : Symbol X k) (hu : u ∈ Q) : mul (boundedGraph T) (G u) = mul (G u) (boundedGraph T) := by
      rw [← hT]
      exact htests u hu f ⟨T,hT⟩
    rw [hT]
    exact intertwines_of_tests hG Q hQ hdet T hcT g
  · rintro ⟨T,hT⟩
    have hcT (u : Symbol X k) (hu : u ∈ Q) : mul (boundedGraph T) (F u) = mul (F u) (boundedGraph T) := by
      rw [← hT]
      exact htests' u hu g ⟨T,hT⟩
    rw [hT]
    exact intertwines_of_tests hF Q hQ hdet T hcT f

private theorem cross_eq_of_bounded_symbols {F G : Symbol X k → Relation H} (hF : Calculus F) (hG : Calculus G)
    (hincl : ∀ f g, InclusionPair (k := k) (F f) (G g))
    (f g : Symbol X k) (hf : BoundedSymbol f) (hg : BoundedSymbol g) : mul (F f) (G g) = mul (G g) (F f) :=
  le_antisymm ((hincl f g).1 (hF.2.2.1 f hf).1) ((hincl f g).2 (hG.2.2.1 g hg).1)

private theorem chosen_calculus {A : Relation H}
    (h : ∃ F, CalculusFor (k := k) A F) : CalculusFor (k := k) A (spectralValue A) := by
  unfold spectralValue operatorCalculus
  rw [dif_pos h]
  exact Classical.choose_spec h

private theorem strong_characterizations (A B : Relation H)
    (hA : ∃ F, CalculusFor (k := k) A F) (hB : ∃ F, CalculusFor (k := k) B F) :
    (StronglyCommute (k := k) A B ↔
      mul (transformZ (k := k) A) (transformZ (k := k) B) = mul (transformZ (k := k) B) (transformZ (k := k) A)) ∧
    (StronglyCommute (k := k) A B ↔
      ∀ f g : Symbol k k, BoundedOperator (k := k) (spectralValue A f) ∨ BoundedOperator (k := k) (spectralValue B g) →
        (BoundedOperator (k := k) (spectralValue A f) →
          mul (spectralValue A f) (spectralValue B g) ⊆ mul (spectralValue B g) (spectralValue A f)) ∧
        (BoundedOperator (k := k) (spectralValue B g) →
          mul (spectralValue B g) (spectralValue A f) ⊆ mul (spectralValue A f) (spectralValue B g))) ∧
    (StronglyCommute (k := k) A B ↔
      ∀ f g : Symbol k k, BoundedSymbol f → BoundedSymbol g →
        mul (spectralValue A f) (spectralValue B g) = mul (spectralValue B g) (spectralValue A f)) ∧
    (StronglyCommute (k := k) A B ↔
      ∀ (C : Set k) (hC : MeasurableSet C) (D : Set k) (hD : MeasurableSet D),
        mul (spectralValue A (indicator C hC)) (spectralValue B (indicator D hD)) =
          mul (spectralValue B (indicator D hD)) (spectralValue A (indicator C hC))) := by
  let F : Symbol k k → Relation H := spectralValue A
  let G : Symbol k k → Relation H := spectralValue B
  have hF : CalculusFor A F := chosen_calculus hA
  have hG : CalculusFor B G := chosen_calculus hB
  have hq (h : StronglyCommute (k := k) A B) :=
    inclusion_of_cross_tests hF.1 hG.1 _ ts_test_bounded ts_unique ((strongly_commute_iff_ts hF hG).mp h)
  have hb := cross_eq_of_bounded_symbols hF.1 hG.1
  have back (h : ∀ f g, InclusionPair (k := k) (F f) (G g)) : StronglyCommute (k := k) A B :=
    (strongly_commute_iff_ts hF hG).mpr (fun f hf g hg => hb h f g (ts_test_bounded f hf) (ts_test_bounded g hg))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    exact hb (hq h) zSymbol zSymbol z_bounded z_bounded
  · intro h
    apply back
    apply inclusion_of_cross_tests hF.1 hG.1 ({zSymbol} : Set (Symbol k k)) ?_ z_unique
    · intro f hf g hg
      rw [Set.mem_singleton_iff] at hf hg
      rw [hf,hg]
      exact h
    · intro f hf
      rw [Set.mem_singleton_iff] at hf
      rw [hf]
      exact z_bounded
  · intro h f g _
    exact hq h f g
  · intro h
    apply back
    intro f g
    exact ⟨fun hf => (h f g (Or.inl hf)).1 hf, fun hg => (h f g (Or.inr hg)).2 hg⟩
  · intro h
    exact hb (hq h)
  · intro h
    exact (strongly_commute_iff_ts hF hG).mpr (fun f hf g hg => h f g (ts_test_bounded f hf) (ts_test_bounded g hg))
  · intro h C hC D hD
    exact hb (hq h) _ _ (indicator_bounded C hC) (indicator_bounded D hD)
  · intro h
    apply back
    apply inclusion_of_cross_tests hF.1 hG.1 indicatorTests indicator_test_bounded indicator_unique
    rintro f ⟨C,hC,rfl⟩ g ⟨D,hD,rfl⟩
    exact h C hC D hD


-- The one-operator case is the joint calculus indexed by `Fin 1`.
private theorem single_spectral_calculus (A : Relation H) (hA : SpectralAdmissible (k := k) A) :
    ∃ F, CalculusFor (k := k) A F := by
  obtain ⟨F,hF,_⟩ := spectral_general (d := 1) (fun _ => A) inferInstance (fun _ => hA)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  have hp : Measurable (fun z : Fin 1 → k => z 0) := measurable_pi_apply 0
  refine ⟨push F (fun z => z 0) hp, calculus_pushforward F hF.1 _ hp, ?_⟩
  exact hF.2 0

end QAlgorithms.Papers.Independent.Claimed50.P05

open QAlgorithms.Papers.Independent.Claimed50.P05

variable {k : Type*} [RCLike k]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace k H] [CompleteSpace H]

theorem solution (A B : Relation H)
    (hA : SpectralAdmissible (k := k) A) (hB : SpectralAdmissible (k := k) B) :
    (StronglyCommute (k := k) A B ↔
      mul (transformZ (k := k) A) (transformZ (k := k) B) = mul (transformZ (k := k) B) (transformZ (k := k) A)) ∧
    (StronglyCommute (k := k) A B ↔
      ∀ f g : QAlgorithms.Papers.Independent.Claimed50.P05.Symbol k k, BoundedOperator (k := k) (spectralValue A f) ∨ BoundedOperator (k := k) (spectralValue B g) →
        (BoundedOperator (k := k) (spectralValue A f) →
          mul (spectralValue A f) (spectralValue B g) ⊆ mul (spectralValue B g) (spectralValue A f)) ∧
        (BoundedOperator (k := k) (spectralValue B g) →
          mul (spectralValue B g) (spectralValue A f) ⊆ mul (spectralValue A f) (spectralValue B g))) ∧
    (StronglyCommute (k := k) A B ↔
      ∀ f g : QAlgorithms.Papers.Independent.Claimed50.P05.Symbol k k, BoundedSymbol f → BoundedSymbol g →
        mul (spectralValue A f) (spectralValue B g) = mul (spectralValue B g) (spectralValue A f)) ∧
    (StronglyCommute (k := k) A B ↔
      ∀ (C : Set k) (hC : MeasurableSet C) (D : Set k) (hD : MeasurableSet D),
        mul (spectralValue A (indicator C hC)) (spectralValue B (indicator D hD)) =
          mul (spectralValue B (indicator D hD)) (spectralValue A (indicator C hC))) := by
  exact strong_characterizations A B (single_spectral_calculus A hA) (single_spectral_calculus B hB)
