-- Prove2me | Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:26.671047+00:00
-- url     : https://prove2.me/theorems/caf2dde1-4ea5-523b-887e-24c2032e598b
-- title:
--   Leaf Roof Et PPf
-- statement:
--   Definitions and structural lemmas for Leaf Roof Et PPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafRoofEtPPf.lean

import Definitions.hex_cf.hex_c6.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E6Cut TensorProduct
namespace LateralTheory.E.LeafRoofEtPPf
def LeafQuotEt : Prop := ∀ (d : ℕ) {C B : Type} [CommRing C] [CommRing B] (φ : MvPolynomial (Fin d) C →+* B), φ.Etale →
  ((Ideal.Quotient.mk (varIdeal φ)).comp (φ.comp MvPolynomial.C)).Etale
def LeafPolyEt : Prop := ∀ (d : ℕ) {C B D : Type} [CommRing C] [CommRing B] [CommRing D] [Algebra C D]
  (φ : MvPolynomial (Fin d) C →+* B), φ.Etale →
  letI := (φ.comp MvPolynomial.C).toAlgebra
  (MvPolynomial.eval₂Hom (Algebra.TensorProduct.includeRight : D →ₐ[C] B ⊗[C] D).toRingHom
     (fun j => φ (MvPolynomial.X j) ⊗ₜ[C] (1:D))).Etale
end LateralTheory.E.LeafRoofEtPPf


