-- Prove2me | Definitions.hex_bb.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosCompatOfBase
-- name    : Formalism_LocalToGlobal_GroupLattices_LevelGatherings_PosCompatOfBase
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:37:22.772118+00:00
-- url     : https://prove2.me/theorems/bba974c3-2a54-5989-819d-f984e587ba7c
-- title:
--   Pos Compat Of Base
-- statement:
--   Definitions and structural lemmas for Pos Compat Of Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/LevelGatherings/PosCompatOfBase.lean

import Definitions.hex_09.hex_62.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_LevelGatherings
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.UG Formalism.MainNotions.G Formalism.FrobeniusOrbits
open scoped TensorProduct
namespace Formalism.L2.G
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {W Qq Kf : Type} [CommRing W] [Field Qq] [Algebra W Qq] [Field Kf]
def PosCompat {R : Ranks} (H : Host R) (h : R.MA) (ι : Qq →+* Kf) (σ : Qq ≃+* Qq)
    (iw : Fin (nOrb (zPsi R.toFrame h)) → (H.E →+* Qq)) (iK : Kf →+* ℂ_[p]) (lam : (algebraicClosure ℚ ℂ) →+* ℂ_[p]) : Prop :=
  ∀ (v : Fin (nOrb (zPsi R.toFrame h))) (s : Fin (orderOf (zPsi R.toFrame h))) (x : H.E),
    iK (ι ((σ ^ s.val) (iw v x))) =
      lamV lam (H.emb (((posG (zPsi R.toFrame h) ⟨v, s⟩ : R.Psi) : R.GG) * R.cc ^ s.val) x)
end Formalism.L2.G


