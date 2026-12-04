-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.cohOn_pull_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:07:59.939358+00:00
-- url     : https://prove2.me/submissions/cecb5fd5-ae64-40ed-abeb-31e3c12a6357

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
import Theorems.hex_94.hex_70.Thm_GlobalTheory_SheafPull_pull_pull
import Theorems.hex_a0.hex_ff.Thm_P2M_GlobalTheory_cohOn_toH__pull_eaeb17a43a22


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {X Y Z : Scheme.{0}} {R : Type} [CommRing R] [Algebra R Γ(X, ⊤)]
    [Algebra R Γ(Y, ⊤)] [Algebra R Γ(Z, ⊤)] {b : Y ⟶ X} {a : Z ⟶ Y}
    (hb : ∀ r, b.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) (RingHom.id R r))
    (ha : ∀ r, a.appTop (algebraMap R Γ(Y, ⊤) r) = algebraMap R Γ(Z, ⊤) (RingHom.id R r))
    (hab : ∀ r, (a ≫ b).appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Z, ⊤) (RingHom.id R r))
    {F : X.Modules} {G : Y.Modules} {H : Z.Modules} (φ : F ⟶ (Scheme.Modules.pushforward b).obj G)
    (ψ : G ⟶ (Scheme.Modules.pushforward a).obj H) {V : X.Opens} {W : Y.Opens} {T : Z.Opens}
    (h₁ : W ≤ b ⁻¹ᵁ V) (h₂ : T ≤ a ⁻¹ᵁ W) (h : T ≤ (a ≫ b) ⁻¹ᵁ V) (n : ℕ) (x : cohOn F V n) :
    cohOn.pull ha ψ h₂ n (cohOn.pull hb φ h₁ n x) =
      cohOn.pull hab (φ ≫ (Scheme.Modules.pushforward b).map ψ ≫
        (Scheme.Modules.pushforwardComp a b).hom.app H) h n x := by
  apply (cohOn.toH' H T n).injective
  rw [cohOn.toH'_pull, cohOn.toH'_pull, cohOn.toH'_pull]
  exact SheafPull.pull_pull.{0, 0, 0} b.base a.base _ _ n _ _ _
end GlobalTheory.HodgeCoh
