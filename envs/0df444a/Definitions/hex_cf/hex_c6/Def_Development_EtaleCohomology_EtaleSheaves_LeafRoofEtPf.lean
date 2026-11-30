-- Prove2me | Definitions.hex_cf.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:29:17.623523+00:00
-- url     : https://prove2.me/theorems/cfc6f9e3-998d-5bf6-a063-618ce7dfb754
-- title:
--   Leaf Roof Et Pf
-- statement:
--   Definitions and structural lemmas for Leaf Roof Et Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofEtPf.lean

import Definitions.hex_dd.hex_e0.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofPf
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
namespace LateralTheory.E.LeafRoofEtPf
def LeafRoofEtP : Prop := ∀ (d : ℕ) {C B : Type} [CommRing C] [CommRing B] (φ : MvPolynomial (Fin d) C →+* B), φ.Etale →
  ∃ (P : Type) (_ : CommRing P) (a : B →+* P) (b : MvPolynomial (Fin d) (B ⧸ varIdeal φ) →+* P)
    (m : P →+* B ⧸ varIdeal φ) (e : P), a.Etale ∧ b.Etale ∧ (∀ j, a (φ (MvPolynomial.X j)) = b (MvPolynomial.X j)) ∧
    m.comp a = Ideal.Quotient.mk _ ∧ m.comp b = MvPolynomial.constantCoeff ∧
    m e = 0 ∧ e * e - e ∈ Ideal.span (Set.range fun j => b (MvPolynomial.X j)) ∧
    ∀ x, m x = 0 → x ∈ Ideal.span (Set.range fun j => b (MvPolynomial.X j)) ⊔ Ideal.span {e}
end LateralTheory.E.LeafRoofEtPf


