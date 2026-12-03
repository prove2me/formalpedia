-- Prove2me | solution 1 for GlobalTheory.coh.disjointRestrictEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:35:53.431161+00:00
-- url     : https://prove2.me/submissions/9d12f3fc-ca57-435e-8cf3-3f3a49fa7e70

import Mathlib
import Definitions.hex_37.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_HigherDirectImagesVanishOfIsAffineHom
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Theorems.hex_a0.hex_5f.Thm_GlobalTheory_SheafPull_pull_res
import Theorems.hex_a3.hex_b6.Thm_GlobalTheory_cohOn_pull_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace Opposite
universe w t v u
noncomputable section
open GlobalTheory
variable {X : Scheme.{u}} (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)] {κ : Type w}
  {V : X.Opens} {U : κ → X.Opens}
variable {Y : κ → Scheme.{u}} (j : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (j i)]
  [∀ i, Algebra R Γ(Y i, ⊤)]
  (hj : ∀ i r, (j i).appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y i, ⊤) r)
  (hc : ⨆ i, (j i).opensRange = ⊤)
  (hd : Pairwise fun a b => Disjoint (j a).opensRange (j b).opensRange)
namespace GlobalTheory
namespace coh
theorem _root_.solution (F : X.Modules) (n : ℕ) (x : coh F n) (i : κ) :
    coh.disjointRestrictEquiv R j hj hc hd F n x i =
      cohOn.pull (σ := RingHom.id R) (hj i) (G := F.restrict (j i))
        ((Scheme.Modules.restrictAdjunction (j i)).unit.app F) (V := ⊤) (W := ⊤) le_top n x :=
  cohOn.pull_res (σ := RingHom.id R) (hj i) (G := F.restrict (j i)) _ le_top _ x
end coh
end GlobalTheory
