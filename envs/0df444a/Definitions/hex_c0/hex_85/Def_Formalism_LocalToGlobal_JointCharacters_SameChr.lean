-- Prove2me | Definitions.hex_c0.hex_85.Def_Formalism_LocalToGlobal_JointCharacters_SameChr
-- name    : Formalism_LocalToGlobal_JointCharacters_SameChr
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:26:39.601089+00:00
-- url     : https://prove2.me/theorems/c085e0e7-c47c-5cef-8b7c-62a8f3320e55
-- title:
--   Same Chr
-- statement:
--   Definitions and structural lemmas for Same Chr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/JointCharacters/SameChr.lean

import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField ReciprocityTheory.Neutral.Bridge.HCFR
open scoped TensorProduct
namespace Formalism.L2.JoinChr
open Formalism.L2.Theta Formalism.L2.Host
structure SameChr {D : D7} {X : ThetaX D} {C : CharFrame D} {nch : NChoice D} {Tp : TupTied D C nch}
    (T : ThetaTied D X) (H : ThetaChrTied D C nch Tp X) : Prop where

  idem : ∀ P : HeightOneSpectrum (𝓞 D.host.E), ∃ e, IsPlIdem D e P

  fin : ∀ (c : X.Chr) (P : HeightOneSpectrum (𝓞 D.host.E)) (e : AE D), IsPlIdem D e P →
    ∀ (k : D.host.Eˣ) (x : (AE D)ˣ), (x : AE D) = locE D e (k : D.host.E) →
      ((T.eChr c x : Circle) : ℂ) = (((H.eChr c).locK P k : ℂˣ) : ℂ)

  inf : ∀ θ, IsInfFam (D := D) θ → ∀ (c : X.Chr) (τ : D.what₂.Tau) (k : D.host.Eˣ) (x : (AE D)ˣ),
    IsInfLoc D θ τ (k : D.host.E) (x : AE D) →
      ((T.eChr c x : Circle) : ℂ) = (((H.eChr c).locInf (plOf D θ τ) (atInf (plOf D θ τ) k) : ℂˣ) : ℂ)
end Formalism.L2.JoinChr
end


