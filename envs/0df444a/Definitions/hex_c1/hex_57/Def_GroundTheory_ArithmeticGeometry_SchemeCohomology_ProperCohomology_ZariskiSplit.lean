-- Prove2me | Definitions.hex_c1.hex_57.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
-- name    : GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:40:33.184755+00:00
-- url     : https://prove2.me/theorems/c157c0e7-81b6-5599-af08-0e51c8a03b8b
-- title:
--   Zariski Split
-- statement:
--   Definitions and structural lemmas for Zariski Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ZariskiSplit.lean

import Mathlib
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Theorems.hex_25.hex_cc.Thm_GroundTheory_Arith_SchemeCoh_sheaf_eq_of_locally
import Theorems.hex_1f.hex_19.Thm_GroundTheory_Arith_SchemeCoh_sheaf_exists_glue
import Theorems.hex_7f.hex_4f.Thm_GroundTheory_Arith_SchemeCoh_supportedIn_fibreQuot_closedFibre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]
lemma existsUnique_glue_of_supportedIn {F : X.Modules} {T : Set X}
    (hF : Scheme.Modules.SupportedIn F T) {W₁ W₂ : X.Opens} (hcov : W₁ ⊔ W₂ = ⊤)
    (hdisj : Disjoint ((W₁ ⊓ W₂ : X.Opens) : Set X) T) (s₁ : Γ(F, W₁)) (s₂ : Γ(F, W₂)) :
    ∃! s : Γ(F, ⊤), resF F (le_top : W₁ ≤ ⊤) s = s₁ ∧ resF F (le_top : W₂ ≤ ⊤) s = s₂ := by
  have hzero : ∀ {V : X.Opens}, V ≤ W₁ ⊓ W₂ → ∀ t : Γ(F, V), t = 0 := fun hV t =>
    hF _ (Set.disjoint_of_subset_left hV hdisj) t
  let Wf : ULift.{u} Bool → X.Opens := fun b => if b.down then W₁ else W₂
  have hWf : ∀ b c : ULift.{u} Bool, Wf b ⊓ Wf c ≤ W₁ ⊓ W₂ ∨ b = c := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩
    · exact Or.inr rfl
    · exact Or.inl (le_of_eq (inf_comm _ _))
    · exact Or.inl le_rfl
    · exact Or.inr rfl
  let sf : ∀ b, ToType ((modulesAb F).1.obj (op (Wf b))) := fun b => by
    rcases b with ⟨_ | _⟩
    · exact s₂
    · exact s₁
  have hcovx : ∀ x ∈ (⊤ : X.Opens), ∃ b, x ∈ Wf b := fun x _ => by
    have : x ∈ W₁ ⊔ W₂ := hcov ▸ trivial
    rcases this with h | h
    · exact ⟨⟨true⟩, h⟩
    · exact ⟨⟨false⟩, h⟩
  obtain ⟨s, hs⟩ := sheaf_exists_glue (modulesAb F) (V := ⊤) Wf (fun _ => le_top) hcovx sf
    (fun b c => by
      rcases hWf b c with h | rfl
      · exact (hzero h _).trans (hzero h _).symm
      · rfl)
  refine ⟨s, ⟨hs ⟨true⟩, hs ⟨false⟩⟩, fun t ht => ?_⟩
  apply sheaf_eq_of_locally (modulesAb F) t s
  intro x _
  have : x ∈ W₁ ⊔ W₂ := hcov ▸ trivial
  rcases this with h | h
  · exact ⟨W₁, le_top, h, ht.1.trans (hs ⟨true⟩).symm⟩
  · exact ⟨W₂, le_top, h, ht.2.trans (hs ⟨false⟩).symm⟩
variable {W₁ W₂ : X.Opens} (hcov : W₁ ⊔ W₂ = ⊤)
  (hdisj : Disjoint ((W₁ ⊓ W₂ : X.Opens) : Set X) (closedFibre (A := A) X))
variable (A) in

def splitSection (n : ℕ) : Γ(fibreQuot A X n, ⊤) :=
  (existsUnique_glue_of_supportedIn (supportedIn_fibreQuot_closedFibre n) hcov hdisj
    (resF (fibreQuot A X n) (le_top : W₁ ≤ ⊤) (fibreOne A X n)) 0).exists.choose
variable (A X) in

abbrev fibreTower : ∀ n, Sheaf.H.{u} (modulesAb (fibreQuot A X (n + 1))) 0 →ₗ[A]
    Sheaf.H.{u} (modulesAb (fibreQuot A X n)) 0 :=
  fun n => H.linearMap A (quotPowMap (maximalIdeal A) (𝟙_ X.Modules) n) 0
section Connected
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]
end Connected
end
end GroundTheory.Arith.SchemeCoh


