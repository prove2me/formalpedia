-- Prove2me | Definitions.hex_dd.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafRoofPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:26:06.438713+00:00
-- url     : https://prove2.me/theorems/dde00e05-dddd-56a0-8c5c-3c07f4c8f989
-- title:
--   Leaf Roof Pf
-- statement:
--   Definitions and structural lemmas for Leaf Roof Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofPf.lean

import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut
namespace LateralTheory.E.LeafRoofPf
def LeafRoofEt : Prop := ∀ (d : ℕ) {C B : Type} [CommRing C] [CommRing B] (φ : MvPolynomial (Fin d) C →+* B), φ.Etale →
  ∃ (P : Type) (_ : CommRing P) (a : B →+* P) (b : MvPolynomial (Fin d) (B ⧸ varIdeal φ) →+* P)
    (m : P →+* B ⧸ varIdeal φ) (g : P), a.Etale ∧ b.Etale ∧ (∀ j, a (φ (MvPolynomial.X j)) = b (MvPolynomial.X j)) ∧
    m.comp a = Ideal.Quotient.mk _ ∧ m.comp b = MvPolynomial.constantCoeff ∧ m g = 1 ∧
    ∀ x, m x = 0 → ∃ n : ℕ, g ^ n * x ∈ Ideal.span (Set.range fun j => b (MvPolynomial.X j))
def LeafKerC : Prop := ∀ (d : ℕ) (D : Type) [CommRing D] (p : MvPolynomial (Fin d) D),
  MvPolynomial.constantCoeff p = 0 → p ∈ varIdeal (RingHom.id (MvPolynomial (Fin d) D))
end LateralTheory.E.LeafRoofPf


