-- Prove2me | Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
-- name    : Development_EtaleCohomology_EtaleSheaves_TorEtPf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T19:53:44.981572+00:00
-- url     : https://prove2.me/theorems/ba34c8f1-770a-5130-875b-7300a4e69fb3
-- title:
--   Tor Et Pf
-- statement:
--   Definitions and structural lemmas for Tor Et Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TorEtPf.lean

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
namespace LateralTheory.E.TorEtPf
def LocalGlue : Prop := ∀ (S C ι : Type) [CommRing S] [CommRing C] [Algebra S C] [Fintype ι] [Nonempty ι] (f g : S),
  Ideal.span {f, g} = ⊤ →
  Nonempty (Localization.Away (algebraMap S C f) ≃ₐ[S] (ι → Localization.Away f)) →
  Nonempty (Localization.Away (algebraMap S C g) ≃ₐ[S] (ι → Localization.Away g)) →
  Algebra.Etale S C ∧ Module.Finite S C ∧ Function.Surjective (PrimeSpectrum.comap (algebraMap S C))
def LocF : Prop := ∀ (q : ℕ) [NeZero q] (S : Type) [CommRing S] (f g : S), Ideal.span {f, g} = ⊤ →
  ∀ (ε : ZMod q → Localization.Away (f * g)) (hε : CompleteOrthogonalIdempotents ε),
  letI := (torMap f g hε).toAlgebra
  Nonempty (Localization.Away (algebraMap S (Tor f g hε) f) ≃ₐ[S] (ZMod q → Localization.Away f))
def LocG : Prop := ∀ (q : ℕ) [NeZero q] (S : Type) [CommRing S] (f g : S), Ideal.span {f, g} = ⊤ →
  ∀ (ε : ZMod q → Localization.Away (f * g)) (hε : CompleteOrthogonalIdempotents ε),
  letI := (torMap f g hε).toAlgebra
  Nonempty (Localization.Away (algebraMap S (Tor f g hε) g) ≃ₐ[S] (ZMod q → Localization.Away g))
def LocalEF : Prop := ∀ (S C ι : Type) [CommRing S] [CommRing C] [Algebra S C] [Fintype ι] [Nonempty ι] (f g : S),
  Ideal.span {f, g} = ⊤ →
  Nonempty (Localization.Away (algebraMap S C f) ≃ₐ[S] (ι → Localization.Away f)) →
  Nonempty (Localization.Away (algebraMap S C g) ≃ₐ[S] (ι → Localization.Away g)) →
  Algebra.Etale S C ∧ Module.Finite S C
def pr1 {q : ℕ} [NeZero q] {S : Type} [CommRing S] (f g : S) {ε : ZMod q → Localization.Away (f * g)}
    (hε : CompleteOrthogonalIdempotents ε) : Tor f g hε →+* (ZMod q → Localization.Away f) :=
  (RingHom.fst _ _).comp (Tor f g hε).subtype
def ProjF : Prop := ∀ (q : ℕ) [NeZero q] (S : Type) [CommRing S] (f g : S), Ideal.span {f, g} = ⊤ →
  ∀ (ε : ZMod q → Localization.Away (f * g)) (hε : CompleteOrthogonalIdempotents ε),
  letI := (torMap f g hε).toAlgebra
  letI := (pr1 f g hε).toAlgebra
  IsLocalization.Away (algebraMap S (Tor f g hε) f) (ZMod q → Localization.Away f)
def pr2 {q : ℕ} [NeZero q] {S : Type} [CommRing S] (f g : S) {ε : ZMod q → Localization.Away (f * g)}
    (hε : CompleteOrthogonalIdempotents ε) : Tor f g hε →+* (ZMod q → Localization.Away g) :=
  (RingHom.snd _ _).comp (Tor f g hε).subtype
def ProjG : Prop := ∀ (q : ℕ) [NeZero q] (S : Type) [CommRing S] (f g : S), Ideal.span {f, g} = ⊤ →
  ∀ (ε : ZMod q → Localization.Away (f * g)) (hε : CompleteOrthogonalIdempotents ε),
  letI := (torMap f g hε).toAlgebra
  letI := (pr2 f g hε).toAlgebra
  IsLocalization.Away (algebraMap S (Tor f g hε) g) (ZMod q → Localization.Away g)
end LateralTheory.E.TorEtPf


