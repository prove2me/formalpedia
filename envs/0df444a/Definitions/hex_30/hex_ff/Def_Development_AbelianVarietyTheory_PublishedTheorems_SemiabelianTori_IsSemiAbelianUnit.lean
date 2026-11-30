-- Prove2me | Definitions.hex_30.hex_ff.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_IsSemiAbelianUnit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:13:11.402262+00:00
-- url     : https://prove2.me/theorems/30ff9f3f-c232-4798-a9ba-2118574bbb79
-- title:
--   Is Semi Abelian Unit
-- statement:
--   Definitions and structural lemmas for Is Semi Abelian Unit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/SemiabelianTori/IsSemiAbelianUnit.lean

import Mathlib
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_28.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentationDiagMap
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.Published.SemiAbelianHomExtension.Edge
open GlobalTheory.ExtUnique
def Concl {S : Scheme.{0}} (U : S.Opens) (G H : Over S) [GrpObj G] [GrpObj H] : Prop :=
  ∀ f : (Over.pullback U.ι).obj G ⟶ (Over.pullback U.ι).obj H, IsMonHom f →
    ∃! F : G ⟶ H, IsMonHom F ∧ (Over.pullback U.ι).map F = f
end GlobalTheory.Published.SemiAbelianHomExtension.Edge


