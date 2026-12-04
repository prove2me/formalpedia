-- Prove2me | Definitions.hex_b1.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCupProductInvariantUnramifiedHom
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameCupProductInvariantUnramifiedHom
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T22:31:57.061714+00:00
-- url     : https://prove2.me/theorems/b176f283-a7e4-54c9-a386-fc70bebc3bfa
-- title:
--   Tame Cup Product Invariant Unramified Hom
-- statement:
--   Definitions and structural lemmas for Tame Cup Product Invariant Unramified Hom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TameCupProductInvariantUnramifiedHom.lean

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_8a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TamePairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel GlobalTheory.StepTwo GlobalTheory.TwistDet GlobalTheory.NewPrime GlobalTheory.Published.PoitouTate
namespace GlobalTheory.TamePairing
open GlobalTheory.TameQuot
end GlobalTheory.TamePairing


