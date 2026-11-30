-- Prove2me | Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
-- name    : Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:25:00.43089+00:00
-- url     : https://prove2.me/theorems/2657ff1d-8eea-5ffa-b21f-8fc64fdd19fb
-- title:
--   Leaf Chart Ring Pf
-- statement:
--   Definitions and structural lemmas for Leaf Chart Ring Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChartRingPf.lean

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
namespace LateralTheory.E.LeafChartRingPf
open MvPolynomial
def coordMap {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {d e : ℕ} (g : B)
    (y : Fin e → B) (t : Fin d → B) : MvPolynomial (Fin d) (MvPolynomial (Fin e) A) →+* Localization.Away g :=
  MvPolynomial.eval₂Hom (MvPolynomial.aeval (fun k => algebraMap B (Localization.Away g) (y k))).toRingHom
    (fun j => algebraMap B (Localization.Away g) (t j))
def LeafCoords : Prop := ∀ (d e : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B),
  Algebra.IsStandardSmoothOfRelativeDimension (e + d) A B → Algebra.IsStandardSmoothOfRelativeDimension e A (B ⧸ I) →
  ∀ P : Ideal B, P.IsPrime → I ≤ P → ∃ g ∉ P, ∃ (t : Fin d → B) (y : Fin e → B),
    I.map (algebraMap B (Localization.Away g)) = Ideal.span (Set.range fun j => algebraMap B (Localization.Away g) (t j)) ∧
    LinearIndependent (Localization.Away g) (Sum.elim
      (fun k => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (y k)))
      (fun j => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (t j)))) ∧
    Submodule.span (Localization.Away g) (Set.range (Sum.elim
      (fun k => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (y k)))
      (fun j => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (t j))))) = ⊤
def LeafJacobian : Prop := ∀ (d e : ℕ) (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (n : ℕ),
  Algebra.IsStandardSmoothOfRelativeDimension n A B → ∀ (g : B) (t : Fin d → B) (y : Fin e → B),
    LinearIndependent (Localization.Away g) (Sum.elim
      (fun k => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (y k)))
      (fun j => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (t j)))) →
    Submodule.span (Localization.Away g) (Set.range (Sum.elim
      (fun k => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (y k)))
      (fun j => KaehlerDifferential.D A (Localization.Away g) (algebraMap B _ (t j))))) = ⊤ →
    (coordMap (A := A) g y t).Etale
end LateralTheory.E.LeafChartRingPf


