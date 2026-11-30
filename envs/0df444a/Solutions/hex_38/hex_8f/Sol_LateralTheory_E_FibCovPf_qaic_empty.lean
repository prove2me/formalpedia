-- Prove2me | solution 1 for LateralTheory.E.FibCovPf.qaic_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:54:45.405668+00:00
-- url     : https://prove2.me/submissions/e77fd8f8-b2a3-4134-bd6f-44dd7940b4fe

import Definitions.hex_b1.hex_c3.Def_Development_EtaleCohomology_EtaleSheaves_LineHighPf
import Definitions.hex_38.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FibCovPf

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
open LateralTheory LateralTheory.E LateralTheory.E.FibCovPf
open LateralTheory.E.t_E2Cut LateralTheory.E.LineHighPf
namespace LateralTheory.E.FibCovPf
theorem _root_.solution (q : ℕ) (B : Type) [CommRing B] [IsDomain B] (hB : AIC B) (hq : IsUnit (q : B))
    {W : Scheme.{0}} [IsEmpty W] : QAIC q W := by
  have : Subsingleton (B ⧸ (⊤ : Ideal B)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  have : IsEmpty (Spec (CommRingCat.of (B ⧸ (⊤ : Ideal B)))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum (B ⧸ (⊤ : Ideal B))))
  exact ⟨B, inferInstance, inferInstance, ⊤, hB, hq, ⟨isInitialOfIsEmpty.uniqueUpToIso isInitialOfIsEmpty⟩⟩
end LateralTheory.E.FibCovPf
