-- Prove2me | Definitions.hex_2a.hex_09.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_OmNatB
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_OmNatB
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T11:17:05.012181+00:00
-- url     : https://prove2.me/theorems/2a091c02-6b49-5f11-b80d-c194c73e864f
-- title:
--   Om Nat B
-- statement:
--   Definitions and structural lemmas for Om Nat B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/OmNatB.lean

import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Onto
open Pb HT
namespace FormNaturality
variable {K : Type} [Field K] {Z Y : Scheme.{0}} {p : Z ⟶ Spec (CommRingCat.of K)}
  {q : Y ⟶ Spec (CommRingCat.of K)}
def phi (u : Y ⟶ Z) (hu : u ≫ p = q) {V : Z.Opens} {V' : Y.Opens} (hV : V' ≤ u ⁻¹ᵁ V) :
    Sec p V →ₐ[K] Sec q V' :=
  { ((u.appLE V V' hV).hom : Γ(Z, V) →+* Γ(Y, V')) with
    commutes' := fun r => by
      have e : p.appLE ⊤ V le_top ≫ u.appLE V V' hV = q.appLE ⊤ V' le_top := by
        rw [Scheme.Hom.appLE_comp_appLE]
        subst hu
        rfl
      exact congrArg (fun f => ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f).hom r) e }
def cl (q : Y ⟶ Spec (CommRingCat.of K)) (V : Y.Opens) : Lifts q V where
  v T g := OmegaRestriction.anyLift q T g
  hv T g := OmegaRestriction.anyLift_spec q T g
end FormNaturality
end CrystallineSemistableComparison.Onto
end


