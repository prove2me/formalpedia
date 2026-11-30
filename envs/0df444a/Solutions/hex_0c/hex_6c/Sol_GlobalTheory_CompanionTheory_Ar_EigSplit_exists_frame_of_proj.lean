-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigSplit.exists_frame_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:02:50.816683+00:00
-- url     : https://prove2.me/submissions/5d6ccde0-dddb-495f-b0b7-e0a358adb123

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigSplit
open Module NumberField
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.EigSplit
theorem _root_.solution (R : Subring Ω) [IsLocalRing R] (M : Submodule R E) {g : ℕ} (b : Fin g → E)
    (hb : LinearIndependent Ω b) (hspan : Submodule.span Ω (Set.range b) = ⊤)
    (hM : M = Submodule.span R (Set.range b)) (e : E →ₗ[Ω] E) (he : e ∘ₗ e = e) (hMe : ∀ v ∈ M, e v ∈ M) :
    ∃ (r r' : ℕ) (f : Fin r → E) (f' : Fin r' → E),
      LinearIndependent Ω (Sum.elim f f') ∧ Submodule.span Ω (Set.range (Sum.elim f f')) = ⊤ ∧
      Submodule.span R (Set.range (Sum.elim f f')) = M ∧ (∀ i, e (f i) = f i) ∧ (∀ i, e (f' i) = 0) := by
  classical
  have hee : ∀ v, e (e v) = e v := fun v => LinearMap.congr_fun he v
  have hbR : LinearIndependent R b := hb.restrict_scalars (by
    intro x y hxy
    simpa [Subring.smul_def] using hxy)
  let bM : Basis (Fin g) R M := by
    rw [hM]; exact Basis.span hbR
  haveI : Module.Free R M := Module.Free.of_basis bM
  haveI : Module.Finite R M := Module.Finite.of_basis bM

  let P : M →ₗ[R] M := LinearMap.restrict (e.restrictScalars R) hMe
  have hPP : ∀ m, P (P m) = P m := fun m => Subtype.ext (hee m)
  let Q : M →ₗ[R] M := LinearMap.id - P
  have hQQ : ∀ m, Q (Q m) = Q m := fun m => by simp [Q, hPP]
  have key : ∀ (A : M →ₗ[R] M), (∀ m, A (A m) = A m) →
      Module.Free R (LinearMap.range A) ∧ Module.Finite R (LinearMap.range A) := by
    intro A hA
    let π : M →ₗ[R] LinearMap.range A := A.rangeRestrict
    let inc : LinearMap.range A →ₗ[R] M := (LinearMap.range A).subtype
    have hπι : π ∘ₗ inc = LinearMap.id := by
      ext ⟨_, m, rfl⟩
      simp [π, inc, hA]
    haveI : Module.Finite R (LinearMap.range A) := Module.Finite.range A
    haveI : Module.Projective R (LinearMap.range A) := Module.Projective.of_split inc π hπι
    exact ⟨Module.free_of_flat_of_isLocalRing, inferInstance⟩
  obtain ⟨h1, h2⟩ := key P hPP
  obtain ⟨h3, h4⟩ := key Q hQQ
  let B := Module.finBasis R (LinearMap.range P)
  let B' := Module.finBasis R (LinearMap.range Q)
  let f : Fin (finrank R (LinearMap.range P)) → E := fun i => ((B i : M) : E)
  let f' : Fin (finrank R (LinearMap.range Q)) → E := fun i => ((B' i : M) : E)
  have hfe : ∀ i, e (f i) = f i := by
    intro i
    obtain ⟨m, hm⟩ := (B i).2
    have : f i = e m := by simp only [f]; rw [← hm]; rfl
    rw [this, hee]
  have hfe' : ∀ i, e (f' i) = 0 := by
    intro i
    obtain ⟨m, hm⟩ := (B' i).2
    have : f' i = (m : E) - e m := by simp only [f']; rw [← hm]; rfl
    rw [this, map_sub, hee, sub_self]
  have hinl : ∀ n : LinearMap.range P, ((n : M) : E) ∈ Submodule.span R (Set.range (Sum.elim f f')) := by
    intro n
    have hmem := Submodule.mem_map_of_mem (f := M.subtype ∘ₗ (LinearMap.range P).subtype) (B.mem_span n)
    rw [Submodule.map_span, ← Set.range_comp] at hmem
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) hmem
  have hinr : ∀ n : LinearMap.range Q, ((n : M) : E) ∈ Submodule.span R (Set.range (Sum.elim f f')) := by
    intro n
    have hmem := Submodule.mem_map_of_mem (f := M.subtype ∘ₗ (LinearMap.range Q).subtype) (B'.mem_span n)
    rw [Submodule.map_span, ← Set.range_comp] at hmem
    exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inr i, rfl⟩) hmem
  have hspanR : Submodule.span R (Set.range (Sum.elim f f')) = M := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i | i, rfl⟩
      · exact (B i : M).2
      · exact (B' i : M).2
    · intro v hv
      have h := add_mem (hinl ⟨P ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩)
        (hinr ⟨Q ⟨v, hv⟩, LinearMap.mem_range_self _ _⟩)
      simpa [Q] using h
  have hspanΩ : Submodule.span Ω (Set.range (Sum.elim f f')) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : b i ∈ M := hM ▸ Submodule.subset_span ⟨i, rfl⟩
    rw [← hspanR] at h1
    exact Submodule.span_subset_span R Ω _ h1
  let eqv : M ≃ₗ[R] (LinearMap.range P × LinearMap.range Q) := LinearEquiv.ofLinear
    (P.rangeRestrict.prod Q.rangeRestrict)
    ((LinearMap.range P).subtype.coprod (LinearMap.range Q).subtype)
    (by
      have hPQ : ∀ m, P (Q m) = 0 := fun m => by simp [Q, hPP]
      have hQP : ∀ m, Q (P m) = 0 := fun m => by simp [Q, hPP]
      apply LinearMap.ext
      rintro ⟨⟨_, m, rfl⟩, ⟨_, m', rfl⟩⟩
      apply Prod.ext <;> apply Subtype.ext <;> simp [hPP, hQQ, hPQ, hQP])
    (by ext m; simp [Q])
  have hcard : finrank R (LinearMap.range P) + finrank R (LinearMap.range Q) = g := by
    rw [← Module.finrank_prod, ← LinearEquiv.finrank_eq eqv, Module.finrank_eq_card_basis bM, Fintype.card_fin]
  haveI : FiniteDimensional Ω E := Module.Finite.of_basis (Basis.mk hb hspan.ge)
  have hfin : finrank Ω E = g := by
    have := finrank_span_eq_card hb
    rwa [hspan, finrank_top, Fintype.card_fin] at this
  refine ⟨_, _, f, f', ?_, hspanΩ, hspanR, hfe, hfe'⟩
  apply linearIndependent_of_top_le_span_of_card_eq_finrank hspanΩ.ge
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard, hfin]
end GlobalTheory.CompanionTheory.Ar.EigSplit
