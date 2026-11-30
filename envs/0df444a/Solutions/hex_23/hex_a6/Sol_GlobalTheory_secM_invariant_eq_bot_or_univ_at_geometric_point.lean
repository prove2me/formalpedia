-- Prove2me | solution 1 for GlobalTheory.secM_invariant_eq_bot_or_univ_at_geometric_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:47:06.3918+00:00
-- url     : https://prove2.me/submissions/477a56f3-a3f4-40d0-8934-494c0a4e0c61

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecMInvariantEqBotOrUnivAtGeometricPoint
import Theorems.hex_67.hex_7c.Thm_GlobalTheory_GeomPointSections_exists_baseChange_secEquiv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    PolBaseChangeSt → (GlobalSectionsRankAlgClosed → (∀ (S : Scheme.{0}) (P : PolAV S) (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S) (n : ℕ), 1 ≤ n → Module.finrank Γ((Over.mk t).left, ⊤) (SecM P.A P.L n (Over.mk t)) = n ^ P.g)) ∧ (IrredSt → (∀ (S : Scheme.{0}) (P : PolAV S) (K : Type) [Field K] [IsAlgClosed K] (t : Spec (CommRingCat.of K) ⟶ S) (k : ℕ), (k = 1 ∨ 4 ≤ k) → (k : K) ≠ 0 → ∀ W : Submodule Γ((Over.mk t).left, ⊤) (SecM P.A P.L k (Over.mk t)), (∀ (θ : ThetaGrp P.A P.L k (Over.mk t)) (s s' : LB.Sec (LPow P.A P.L k (Over.mk t))), IsActOf P.A P.L k θ s s' → SecM.ofSec P.A s ∈ W → SecM.ofSec P.A s' ∈ W) → W = ⊥ ∨ W = ⊤)) := by
  intro hBC
  refine ⟨fun hH S P K _ _ t n hn => ?_, fun hI S P K _ _ t k hk hk0 W hW => ?_⟩
  · obtain ⟨P', hdim, H⟩ := GeomPointSections.exists_baseChange_secEquiv hBC P t
    obtain ⟨E, σ, hσ, hE, -⟩ := H n
    rw [← hdim, ← hH K P' n hn]
    exact (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ E hσ hE)).symm
  · obtain ⟨P', -, H⟩ := GeomPointSections.exists_baseChange_secEquiv hBC P t
    obtain ⟨E, σ, -, hE, hθ⟩ := H k
    let W' : Submodule Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)
        (SecM P'.A P'.L k (baseOver (Spec (CommRingCat.of K)))) :=
      { carrier := {x | E x ∈ W}
        add_mem' := fun {x y} hx hy => by
          show E (x + y) ∈ W
          rw [E.map_add]; exact W.add_mem hx hy
        zero_mem' := by
          show E 0 ∈ W
          rw [E.map_zero]; exact W.zero_mem
        smul_mem' := fun c x hx => by
          show E (c • x) ∈ W
          rw [hE]; exact W.smul_mem _ hx }
    have key := hI K P' k hk hk0 W' fun θ' s s' hact hs => by
      obtain ⟨θ, h⟩ := hθ θ'
      exact hW θ _ _ (h s s' hact) hs
    refine key.imp (fun e => (Submodule.eq_bot_iff _).2 fun y hy => ?_) (fun e => Submodule.eq_top_iff'.2 fun y => ?_)
    · obtain ⟨x, rfl⟩ := E.surjective y
      rw [(Submodule.eq_bot_iff _).1 e x hy, E.map_zero]
    · obtain ⟨x, rfl⟩ := E.surjective y
      exact Submodule.eq_top_iff'.1 e x
end GlobalTheory
