-- Prove2me | Definitions.hex_a8.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
-- name    : GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueBundlesSecondOfFirst
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:56:03.550292+00:00
-- url     : https://prove2.me/theorems/a83001bf-1741-4ca6-8408-f49cf46da41d
-- title:
--   Glue Bundles Second Of First
-- statement:
--   Definitions and structural lemmas for Glue Bundles Second Of First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/GlueBundlesSecondOfFirst.lean

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
noncomputable section
section Abstract
variable {X : Scheme.{0}} {ι : Type} (U : X.Opens) (Xp : ι → Scheme.{0}) (q : ∀ p, Xp p ⟶ X)
def GlueFrame {G : Scheme.{0}} (t : G ⟶ U) (r : ∀ p, G ⟶ Xp p)
    (h : ∀ p, t ≫ U.ι = r p ≫ q p) : Prop :=
  ∀ (E₀ : (U : Scheme.{0}).Modules) (Ep : ∀ p, (Xp p).Modules), IsVectorBundle E₀ →
    (∀ p, IsVectorBundle (Ep p)) →
    ∀ γ : ∀ p, (Scheme.Modules.pullback (r p)).obj (Ep p) ≅ (Scheme.Modules.pullback t).obj E₀,
    ∃ E : X.Modules, IsVectorBundle E ∧
      ∃ (α : (Scheme.Modules.pullback U.ι).obj E ≅ E₀)
        (β : ∀ p, (Scheme.Modules.pullback (q p)).obj E ≅ Ep p),
        ∀ p, (pbSquare t U.ι (r p) (q p) (h p) E).hom ≫
            (Scheme.Modules.pullback (r p)).map (β p).hom ≫ (γ p).hom =
          (Scheme.Modules.pullback t).map α.hom
end Abstract
section PullbackFacts
variable {A B C D : Scheme.{0}}
@[reassoc]
theorem pullbackComp_inv_congr {G : Scheme.{0}} (ψ : G ⟶ A) {a b : A ⟶ D} (e : a = b)
    (M : D.Modules) (E' : (Scheme.Modules.pullback (ψ ≫ a)).obj M =
      (Scheme.Modules.pullback (ψ ≫ b)).obj M) :
    eqToHom E' ≫ (Scheme.Modules.pullbackComp ψ b).inv.app M =
      (Scheme.Modules.pullbackComp ψ a).inv.app M ≫
        (Scheme.Modules.pullback ψ).map ((Scheme.Modules.pullbackCongr e).hom.app M) := by
  subst e
  simp [Scheme.Modules.pullbackCongr]
end PullbackFacts
section Transport
variable {X : Scheme.{0}} {ι : Type} (U : X.Opens) (Xp : ι → Scheme.{0}) (q : ∀ p, Xp p ⟶ X)
end Transport
section Congr
variable {X : Scheme.{0}} {ι : Type}
end Congr
section Compat
end Compat
section Concrete
variable (X : Scheme.{0}) (S : Finset Nat.Primes)
theorem GlueBundles.primeProd_cast : GroundTheory.Heights₂.Heights.Model.primeProd S = ((primeProd S : ℕ) : ℤ) := by
  simp [GroundTheory.Heights₂.Heights.Model.primeProd, primeProd]
theorem GlueBundles.invOpen_eq :
    GroundTheory.Heights₂.Heights.Model.invOpen (toSpecZ X) (GroundTheory.Heights₂.Heights.Model.primeProd S) =
      invOpen X (primeProd S) := by
  rw [GroundTheory.Heights₂.Heights.Model.invOpen, invOpen, GlueBundles.primeProd_cast]
theorem GlueBundles.genOpen_eq_top : genOpen X (primeProd S) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have hsub := GroundTheory.Heights₂.Heights.Model.range_baseChangeMap_subset (toSpecZ X) ℚ
    (GroundTheory.Heights₂.Heights.Model.primeProd S)
    (GroundTheory.Heights₂.Heights.Model.isUnit_intCast_rat _
      (GroundTheory.Heights₂.Heights.Model.primeProd_ne_zero S)) ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι, GlueBundles.invOpen_eq] at hsub
  exact hsub
instance GlueBundles.isIso_genOpen_ι : IsIso (genOpen X (primeProd S)).ι := by
  rw [GlueBundles.genOpen_eq_top, ← Scheme.topIso_hom]
  infer_instance
def GlueBundles.genToInv : genFib X ⟶ invOpen X (primeProd S) :=
  inv (genOpen X (primeProd S)).ι ≫ genRes X (primeProd S)
end Concrete
end
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model


