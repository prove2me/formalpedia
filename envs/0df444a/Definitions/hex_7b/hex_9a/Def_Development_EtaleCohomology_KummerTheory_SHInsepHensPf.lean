-- Prove2me | Definitions.hex_7b.hex_9a.Def_Development_EtaleCohomology_KummerTheory_SHInsepHensPf
-- name    : Development_EtaleCohomology_KummerTheory_SHInsepHensPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:22:10.303697+00:00
-- url     : https://prove2.me/theorems/7b9aff67-8acc-5000-84d7-d6f934b594e1
-- title:
--   SHInsep Hens Pf
-- statement:
--   Definitions and structural lemmas for SHInsep Hens Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepHensPf.lean

import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.EtC IsLocalRing Polynomial
namespace LateralTheory.KummerTheory
abbrev incMap (κ K A : Type) [Field κ] [Field K] [Algebra κ K] [CommRing A] [Algebra κ A]
    (L : IntermediateField κ K) : A ⊗[κ] L →ₐ[A] A ⊗[κ] K :=
  Algebra.TensorProduct.map (AlgHom.id A A) L.val
end LateralTheory.KummerTheory


