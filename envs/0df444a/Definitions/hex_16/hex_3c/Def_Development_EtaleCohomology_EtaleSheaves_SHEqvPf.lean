-- Prove2me | Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
-- name    : Development_EtaleCohomology_EtaleSheaves_SHEqvPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:38:14.45216+00:00
-- url     : https://prove2.me/theorems/163c64c0-6170-545b-9d77-0b4393336828
-- title:
--   SHEqv Pf
-- statement:
--   Definitions and structural lemmas for SHEqv Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHEqvPf.lean

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
namespace LateralTheory.E.SHEqvPf
open LateralTheory.E.t_E3Cut
def SecBij : Prop := SHSection → ∀ (q : ℕ) [NeZero q] (i : ℤ) {A B : CommRingCat.{0}} (f : A ⟶ B), IsUnit (q : A) →
  SH A → SH B → Function.Bijective (fun s : Sec (tw q i) (Spec A) => Sec.res (Spec.map f) s)
def SecPre : Prop := SHSection → ∀ (q : ℕ) (i : ℤ) (A : CommRingCat.{0}), SH A →
  Function.Bijective (ofRings.sec (twF q i) (Spec A))
def TwFBij : Prop := ∀ (q : ℕ) [NeZero q] (i : ℤ) {A B : CommRingCat.{0}} (f : A ⟶ B), IsUnit (q : A) → SH A → SH B →
  Function.Bijective ((twF q i).map (Spec.map f).appTop).hom
end LateralTheory.E.SHEqvPf


