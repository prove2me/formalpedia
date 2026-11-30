-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.ProjSpace.exists_generatingSections_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:53:30.723041+00:00
-- url     : https://prove2.me/submissions/d41ea148-0c07-4cc0-9ab5-d29cc048da7c

import Mathlib
import Definitions.hex_65.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheafAlt
import Definitions.hex_5d.hex_a7.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_Generation
import Definitions.hex_42.hex_28.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_GlobalGen
import Theorems.hex_2f.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_exists_extend
import Theorems.hex_8c.hex_50.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_twistLinear_surjective
import Theorems.hex_55.hex_a7.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_iSup_stdOpen
import Theorems.hex_fe.hex_e6.Thm_GroundTheory_Arith_SchemeCoh_ProjSpace_isAffineOpen_stdOpen
import Theorems.hex_99.hex_00.Thm_GroundTheory_Arith_SchemeCoh_exists_generatingSections


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
  MvPolynomial
universe w' u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GroundTheory.Arith.SchemeCoh.ProjSpace
variable {A : Type u} [CommRing A] {n : ℕ}
namespace GroundTheory.Arith.SchemeCoh.ProjSpace
theorem _root_.solution (G : (projectiveSpace A n).Modules) (hG : IsCoherent G) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q → ∃ σ : (twist G q).GeneratingSections, σ.IsFiniteType := by
  obtain ⟨hqc, hfin⟩ := hG
  have hfg : ∀ j : Fin (n + 1), ∃ S : Finset Γ(G, stdOpen A n j),
      Submodule.span Γ(projectiveSpace A n, stdOpen A n j) (S : Set Γ(G, stdOpen A n j)) = ⊤ :=
    fun j => (hfin _ (isAffineOpen_stdOpen j)).fg_top
  choose S hS using hfg
  have hext : ∀ p : (j : Fin (n + 1)) × S j, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ t : Γ(twist G m, ⊤), resF (twist G m) (le_top : stdOpen A n p.1 ≤ ⊤) t =
        twistLinear G p.1 m p.2.1 := fun p => exists_extend G p.1 p.2.1
  choose m₀ hm₀ using hext
  refine ⟨Finset.univ.sup m₀, fun q hq => ?_⟩
  have hq' : ∀ p, m₀ p ≤ q := fun p => (Finset.le_sup (f := m₀) (Finset.mem_univ p)).trans hq
  choose t ht using fun p => hm₀ p q (hq' p)
  have hcov : (⨆ i : ULift.{u} (Fin (n + 1)), stdOpen A n i.down) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← iSup_stdOpen (A := A) (n := n)]
    exact iSup_le fun j => le_iSup_of_le (⟨j⟩ : ULift.{u} (Fin (n + 1))) le_rfl
  refine exists_generatingSections (twist G q) (fun i : ULift.{u} (Fin (n + 1)) => stdOpen A n i.down)
    (fun i => isAffineOpen_stdOpen _) hcov t fun ⟨j⟩ => ?_
  rw [eq_top_iff]
  rintro z -
  obtain ⟨w, rfl⟩ := twistLinear_surjective G j q z
  have hw : w ∈ Submodule.span Γ(projectiveSpace A n, stdOpen A n j) (S j : Set Γ(G, stdOpen A n j)) :=
    (hS j).symm ▸ Submodule.mem_top
  have hmap := Submodule.mem_map_of_mem (f := twistLinear G j q) hw
  rw [Submodule.map_span] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨⟨j, ⟨x, hx⟩⟩, ht ⟨j, ⟨x, hx⟩⟩⟩
end GroundTheory.Arith.SchemeCoh.ProjSpace
