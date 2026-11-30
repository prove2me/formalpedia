-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TowerOfTest.splitOver_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:58:07.172978+00:00
-- url     : https://prove2.me/submissions/da1a80b3-e6fb-4cbb-9f6d-252bd671ac7d

import Mathlib
import Definitions.hex_42.hex_ab.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitComps
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_ae.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SplitCompsOfIsTowerOf
import Theorems.hex_d8.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_TowerOfTest_splitOver_field

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TowerOfTest
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
namespace GlobalTheory.CompanionTheory.Ar.TowerOfTest
theorem _root_.solution (F : Type) [Field F] :
    SplitOver (Spec.map (CommRingCat.ofHom (RingHom.id F))) (RingHom.id F) :=
  (splitOver_field F F _).2 fun a _ => ⟨a, rfl⟩
end GlobalTheory.CompanionTheory.Ar.TowerOfTest
