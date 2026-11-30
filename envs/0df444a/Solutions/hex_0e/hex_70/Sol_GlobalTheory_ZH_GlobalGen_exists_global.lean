-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.exists_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:53:46.567397+00:00
-- url     : https://prove2.me/submissions/52956f71-5c1f-4fbc-8cc5-43bf8f555731

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_35.hex_73.Thm_GlobalTheory_ZH_GlobalGen_Spans_of_mul_pow
import Theorems.hex_4f.hex_be.Thm_GlobalTheory_ZH_RatModel_noetherianSpace_of_isNoetherianRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
open DualLattice RatModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {M : RatModel o Ω} {J : Type} [Fintype J] [DecidableEq J]
  (EE : M.Lat J) {Γ : Type} (t : Γ → Ω)
variable {t}
namespace GlobalTheory.ZH.GlobalGen
theorem _root_.solution [IsNoetherianRing o] [Finite Γ] (R : Subalgebra o Ω) (hR : ∀ x, t x ∈ R)
    (h : ∀ z : M.Z, ∃ U : Set M.Z, IsOpen U ∧ z ∈ U ∧ ∃ (A : Type) (_ : Finite A) (a : ℕ) (G : A → J → Ω),
      (∀ k j, G k j ∈ R) ∧ (∀ k, IsSec EE t a (G k)) ∧ ∀ z' ∈ U, Spans EE t a G z') :
    ∃ (A : Type) (_ : Finite A) (a : ℕ) (G : A → J → Ω),
      (∀ k j, G k j ∈ R) ∧ (∀ k, IsSec EE t a (G k)) ∧ ∀ z, Spans EE t a G z := by
  have := M.noetherianSpace_of_isNoetherianRing
  have key := (TopologicalSpace.NoetherianSpace.isCompact (Set.univ : Set M.Z)).induction_on
    (p := fun s => ∃ (A : Type) (_ : Finite A) (a : ℕ) (G : A → J → Ω),
      (∀ k j, G k j ∈ R) ∧ (∀ k, IsSec EE t a (G k)) ∧ ∀ z ∈ s, Spans EE t a G z)
    ⟨Empty, inferInstance, 0, Empty.elim, fun k => k.elim, fun k => k.elim, fun _ h => h.elim⟩
    (fun _ _ hst ⟨A, hA, a, G, h1, h2, h3⟩ => ⟨A, hA, a, G, h1, h2, fun z hz => h3 z (hst hz)⟩) ?_
    (fun z _ => by
      obtain ⟨U, hU, hz, h'⟩ := h z
      exact ⟨U, mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz), h'⟩)
  · obtain ⟨A, hA, a, G, h1, h2, h3⟩ := key
    exact ⟨A, hA, a, G, h1, h2, fun z => h3 z trivial⟩
  rintro s s' ⟨A, hA, a, G, h1, h2, h3⟩ ⟨A', hA', a', G', h1', h2', h3'⟩
  refine ⟨(A × Γ) ⊕ (A' × Γ), inferInstance, a + a',
    Sum.elim (fun p j => G p.1 j * t p.2 ^ a') (fun p j => G' p.1 j * t p.2 ^ a), ?_, ?_, ?_⟩
  · rintro (p | p) j
    · exact mul_mem (h1 _ _) (pow_mem (hR _) _)
    · exact mul_mem (h1' _ _) (pow_mem (hR _) _)
  · rintro (p | p)
    · exact (h2 _).mul_pow EE _ _
    · rw [add_comm]
      exact (h2' _).mul_pow EE _ _
  · rintro z (hz | hz)
    · exact (h3 z hz).of_mul_pow EE rfl fun k y => ⟨.inl (k, y), rfl⟩
    · exact (h3' z hz).of_mul_pow EE (add_comm _ _) fun k y => ⟨.inr (k, y), rfl⟩
end GlobalTheory.ZH.GlobalGen
