-- Prove2me | Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
-- name    : Development_EtaleCohomology_EtaleSheaves_MVSpcPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:46:33.051514+00:00
-- url     : https://prove2.me/theorems/b402fe8b-d7ce-5f20-92b1-f24eea9e05ba
-- title:
--   MVSpc Pf
-- statement:
--   Definitions and structural lemmas for MVSpc Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MVSpcPf.lean

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_92.hex_14.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.MVSpcPf
def Ses : Prop := ∀ (R : Type) [CommRing R] {U V E : Spc} (f : U ⟶ E) (g : V ⟶ E), Cover2 R f g → ∃ w,
  (ShortComplex.mk (biprod.lift ((chains R).map (pullback.fst f g)) (-(chains R).map (pullback.snd f g)))
    (biprod.desc ((chains R).map f) ((chains R).map g)) w).ShortExact
variable {R : Type} [CommRing R] {I : Cx R}
abbrev pc {K L : Cx R} (φ : K ⟶ L) {m : ℤ} (z : Cochain L I m) : Cochain K I m := (Cochain.ofHom φ).comp z (zero_add m)
theorem pc_δ {K L : Cx R} (φ : K ⟶ L) {m : ℤ} (z : Cochain L I m) (m' : ℤ) : δ m m' (pc φ z) = pc φ (δ m m' z) :=
  δ_ofHom_comp φ z m'
end LateralTheory.E.MVSpcPf


