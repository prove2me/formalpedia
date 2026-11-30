-- Prove2me | Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LocFormPf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:46.895132+00:00
-- url     : https://prove2.me/theorems/0d19cfae-c1f8-5cbb-b912-6f40d0aede3a
-- title:
--   Loc Form Pf
-- statement:
--   Definitions and structural lemmas for Loc Form Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
namespace LateralTheory.E.LocFormPf
instance ls (q : ℕ) (i : ℤ) : Presheaf.IsLocallySurjective Scheme.etaleTopology (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q i)) :=
  Presheaf.isLocallySurjective_toSheafify'.{0, 1} (J := Scheme.etaleTopology.{0}) (Scheme.Γ ⋙ twF q i)
def Q (q : ℕ) (i : ℤ) {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) (y : Sec (tw q i) U) (V : Scheme.{0}) (g : V ⟶ U) : Prop :=
  ∃ c : ULift.{1} (ZMod q), Sec.res g y = c • twGen i (ζ.map g.appTop.hom)
end LateralTheory.E.LocFormPf
namespace LateralTheory.E.LocFormPf
def S (q : ℕ) (i : ℤ) (V : Scheme.{0}) (f : Prim q Γ(V, ⊤) →₀ ULift.{1} (ZMod q)) : Sec (tw q i) V :=
  ofRings.sec (twF q i) V (Submodule.Quotient.mk f)
end LateralTheory.E.LocFormPf


