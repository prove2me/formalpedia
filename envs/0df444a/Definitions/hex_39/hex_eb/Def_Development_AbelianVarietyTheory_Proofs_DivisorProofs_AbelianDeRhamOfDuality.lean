-- Prove2me | Definitions.hex_39.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamOfDuality
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamOfDuality
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-11T06:49:41.981936+00:00
-- url     : https://prove2.me/theorems/39eb254a-30ed-5073-87e0-37386b8e49ae
-- title:
--   Abelian De Rham Of Duality
-- statement:
--   Definitions and structural lemmas for Abelian De Rham Of Duality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianDeRhamOfDuality.lean

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_1b.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianDeRhamStructure_8e7d272b1de77790
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_57.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamStructureToFree
import Definitions.hex_a1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidOfFreeOfCrystallineDeRham
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDeRhamPoincareDualityOfCubeDual
import Theorems.hex_f6.hex_fa.Thm_GlobalTheory_CubeDual_abelianDeRham_duality
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_59.hex_ba.Thm_GlobalTheory_Published_AbelianDeRham_rigid_of_free_of_crystallineDeRham
import Theorems.hex_cb.hex_95.Thm_GlobalTheory_abelianDeRhamStructure_toFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
namespace GlobalTheory
theorem abelianDeRham_of_duality (hQ : GlobalTheory.Published.CubeTheorem)
    (hS : GlobalTheory.Published.AbelianDeRhamStructure)
    (hC : GlobalTheory.Published.CrystallineDeRham) (hD : GlobalTheory.Published.DualAbelianScheme)
    (hP : GlobalTheory.Published.PoincareDeRhamDuality) : GlobalTheory.Published.AbelianDeRham := by
  have hF : GlobalTheory.Published.AbelianDeRham.Free := abelianDeRhamStructure_toFree hS
  exact ⟨hF, hS.2.1, hS.2.2,
    GlobalTheory.Published.AbelianDeRham.rigid_of_free_of_crystallineDeRham hF hC,
    GlobalTheory.CubeDual.abelianDeRham_duality hQ hD hP hF⟩
example : GlobalTheory.Published.CubeTheorem → GlobalTheory.Published.AbelianDeRhamStructure →
    GlobalTheory.Published.CrystallineDeRham → GlobalTheory.Published.DualAbelianScheme →
    GlobalTheory.Published.PoincareDeRhamDuality → GlobalTheory.Published.AbelianDeRham :=
  abelianDeRham_of_duality
end GlobalTheory


