-- Prove2me | Definitions.hex_26.hex_b4.Def_Formalism_LocalToGlobal_RatioJoints_IsRatioAt
-- name    : Formalism_LocalToGlobal_RatioJoints_IsRatioAt
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:02:53.469474+00:00
-- url     : https://prove2.me/theorems/26b4f691-de63-5649-9240-c51599037789
-- title:
--   Is Ratio At
-- statement:
--   Definitions and structural lemmas for Is Ratio At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/RatioJoints/IsRatioAt.lean

import Definitions.hex_53.hex_15.Def_Formalism_LocalToGlobal_ThetaChr
import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE
import Theorems.hex_c5.hex_70.Thm_Formalism_CyclotomicNorms_PrismSpan_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open scoped TensorProduct
namespace Formalism.L2.Joints
variable (D : D7)
def finE : Formalism.L2.Theta.AE D →+* D.host.E ⊗[D.host.F] Formalism.L2.Herm.Af D.host.F :=
  (Algebra.TensorProduct.comm D.host.F (Formalism.L2.Herm.Af D.host.F) D.host.E).toRingHom.comp (Formalism.L2.Theta.finPart D)
def IsRatioAt (e : Formalism.L2.Theta.AE D) (k : D.host.E) (y : Formalism.L2.Theta.AE D) : Prop :=
  y * Formalism.L2.Theta.cA D (Formalism.L2.JoinChr.locE D e k) = Formalism.L2.JoinChr.locE D e k
def InPrimeK (x : D.host.E) (p : HeightOneSpectrum (𝓞 D.host.K)) : Prop :=
  ∃ y : 𝓞 D.host.K, ((y : D.host.K) : D.host.E) = x ∧ y ∈ p.asIdeal
open Classical in

def redV (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : Formalism.L2.Forms.kv F v :=
  if h : x ∈ v.adicCompletionIntegers F then IsLocalRing.residue (v.adicCompletionIntegers F) ⟨x, h⟩ else 0
end Formalism.L2.Joints
end


