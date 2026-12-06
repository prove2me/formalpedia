-- Prove2me | solution 1 for GlobalTheory.frame_action_mulEquiv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:59:35.590328+00:00
-- url     : https://prove2.me/submissions/7cd01506-a77e-4b65-9a84-9a2136c39ef4

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_f4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryStabiliserOrthogonalSummand
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ab.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameActionMulEquivFiniteAdelicUnitary
import Theorems.hex_cb.hex_be.Thm_GlobalTheory_T_columnWittFrame_basis_blockGram
import Theorems.hex_90.hex_0b.Thm_GlobalTheory_frame_stabiliser_mulEquiv
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
theorem solution : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F), WittX X u wt → IsAdeleIso X ιA → (∀ a, ιA (sigA X.B.I a) = Formalism.UG.sigR (Formalism.L2.Forms.sigD D) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) (ιA a)) → ∃ (Φ : Hfin X u ≃* Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)), (∀ (h : Hfin X u) y, RepF X wt ιA (h : X.B.I.Gf) y ↔ Φ h = y) := by
  intro D X u wt ιA hW hA hσ
  obtain ⟨Q, Qi, G', h1, h2, hQl, hQe, hQf, hQz, hG', hD⟩ := GlobalTheory.T.columnWittFrame_basis_blockGram D X u wt hW
  set f : X.B.I.E →+* X.B.I.E ⊗[X.B.I.F] Af X.B.I.F := Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) with hf
  have hA1 : Q.map f * Qi.map f = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero f) (map_one f)]
  have hA2 : Qi.map f * Q.map f = 1 := by
    rw [← Matrix.map_mul, h2, Matrix.map_one _ (map_zero f) (map_one f)]
  have hsf : ∀ x, sigA X.B.I (f x) = f (star x) := by
    intro x
    simp only [hf, sigA, Formalism.UG.sigR, Formalism.UG.inclE, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  have hDA : ((Q.map f).map (sigA X.B.I))ᵀ * X.B.I.J.map f * Q.map f =
      Matrix.fromBlocks (((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm).map f) 0 0 (G'.map f) := by
    have hs : (Q.map f).map (sigA X.B.I) = (Q.map (starRingEnd X.B.I.E)).map f := by
      ext i j
      exact hsf (Q i j)
    rw [hs, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, hD, Matrix.fromBlocks_map,
      Matrix.map_zero _ (map_zero f), Matrix.map_zero _ (map_zero f)]
  have hGA : IsUnit (G'.map f).det := by
    have h3 := hG'.map f
    rwa [RingHom.map_det] at h3
  have hGm : (((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm).map f).map ιA =
      (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map
        (Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) := by
    ext i j
    simp only [Matrix.map_apply]
    rw [hf, hA.1, RingEquiv.apply_symm_apply]
  have hH : ∀ x : X.B.I.Gf, x ∈ Hfin X u ↔
      ∀ b, x.1.1 *ᵥ (fun i => (Q.map f) i (Sum.inr b)) = fun i => (Q.map f) i (Sum.inr b) := by
    intro x
    have hcol : ∀ b, (fun i => (Q.map f) i (Sum.inr b)) = incl X.B.I (fun i => Q i (Sum.inr b)) :=
      fun _ => rfl
    have ce : ∀ a, (fun i => Q i (Sum.inr (Sum.inl a))) = X.eR a := fun a => funext fun i => hQe a i
    have cf : ∀ a, (fun i => Q i (Sum.inr (Sum.inr (Sum.inl a)))) = X.fR a :=
      fun a => funext fun i => hQf a i
    have cz : (fun i => Q i (Sum.inr (Sum.inr (Sum.inr ())))) = X.zR u := funext fun i => hQz i
    show (∀ y ∈ fixSet X u, X.B.I.fmat x *ᵥ incl X.B.I y = incl X.B.I y) ↔ _
    constructor
    · intro hx b
      rw [hcol]
      apply hx
      simp only [fixSet, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
      rcases b with a | a | ⟨⟩
      · rw [ce]; exact Or.inl (Or.inl ⟨a, rfl⟩)
      · rw [cf]; exact Or.inl (Or.inr ⟨a, rfl⟩)
      · rw [cz]; exact Or.inr rfl
    · intro hx y hy
      simp only [fixSet, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hy
      rcases hy with (⟨a, rfl⟩ | ⟨a, rfl⟩) | rfl
      · have h4 := hx (Sum.inl a)
        rwa [hcol, ce] at h4
      · have h4 := hx (Sum.inr (Sum.inl a))
        rwa [hcol, cf] at h4
      · have h4 := hx (Sum.inr (Sum.inr ()))
        rwa [hcol, cz] at h4
  obtain ⟨Φ, hΦ⟩ := frame_stabiliser_mulEquiv (Q := Q.map f) (Qi := Qi.map f) (sigA X.B.I)
    (Formalism.UG.sigR (Formalism.L2.Forms.sigD D) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) ιA hσ
    (X.B.I.J.map f) (((Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)).map X.ιE.symm).map f) (G'.map f)
    hA1 hA2 hDA hGA (Formalism.UG.UPts X.B.I.cm.sig X.B.I.J (Af X.B.I.F)) (fun _ => Iff.rfl)
    (Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _))
      (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (fun g => by rw [hGm]; exact Iff.rfl) (Hfin X u) hH
  refine ⟨Φ, fun h y => ?_⟩
  rw [← hΦ h y]
  have hq : ∀ j, qA X wt j = fun l => (Q.map f) l (Sum.inl j) := by
    intro j
    funext l
    show f (X.crd (qFr wt j) l) = f (Q l (Sum.inl j))
    rw [hQl]
  show (∀ j, X.B.I.fmat (h : X.B.I.Gf) *ᵥ qA X wt j = ∑ i, ιA.symm (y.1.1 i j) • qA X wt i) ↔ _
  simp only [hq]
