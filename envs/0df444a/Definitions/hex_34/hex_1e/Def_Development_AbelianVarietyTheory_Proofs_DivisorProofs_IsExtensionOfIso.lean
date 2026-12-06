-- Prove2me | Definitions.hex_34.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionOfIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExtensionOfIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:48:12.288734+00:00
-- url     : https://prove2.me/theorems/341e613c-e232-5d06-b88b-6165d860fec7
-- title:
--   Is Extension Of Iso
-- statement:
--   Definitions and structural lemmas for Is Extension Of Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsExtensionOfIso.lean

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_43.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameOfProjective
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CurveRootGeometry.EigenSeq
section Eigen
variable {X : Scheme.{0}} {O : Type} [CommRing O] {k : Type} [Field k] [Algebra k Γ(X, ⊤)]
  {κ : Type} {τ : κ → (O →+* k)}
variable [DecidableEq κ] (hτ : IsSplitBy τ)
include hτ
end Eigen
end GlobalTheory.CurveRootGeometry.EigenSeq
namespace GlobalTheory.CurveRootGeometry.EigenSeq
end GlobalTheory.CurveRootGeometry.EigenSeq


