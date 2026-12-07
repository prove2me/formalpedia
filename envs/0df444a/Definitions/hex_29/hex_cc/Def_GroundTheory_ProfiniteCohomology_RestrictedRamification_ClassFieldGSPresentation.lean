-- Prove2me | Definitions.hex_29.hex_cc.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSPresentation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:51:10.359179+00:00
-- url     : https://prove2.me/theorems/29cc021f-703e-56c7-a9c8-1e467522454d
-- title:
--   Class Field GSPresentation
-- statement:
--   Definitions and structural lemmas for Class Field GSPresentation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/ClassFieldGSPresentation.lean

import Mathlib
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {S : Set (HeightOneSpectrum (𝓞 K))}
open Classical in

def divisorExponent (D : sDivisor S) (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  if h : v ∈ S then 0 else D ⟨v, h⟩
variable (S)
def principalPresentation : Kˣ →* (∀ w : S, (w.1.adicCompletion K)ˣ) × Multiplicative (sDivisor S) :=
  (MonoidHom.pi fun w : S ↦ (finiteProj w.1).comp (diagonal K)).prod
    (AddMonoidHom.toMultiplicativeRight (divS S))
end
end GroundTheory.ProfCoh


