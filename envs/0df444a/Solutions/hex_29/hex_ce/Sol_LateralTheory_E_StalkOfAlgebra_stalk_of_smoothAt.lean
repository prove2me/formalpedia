-- Prove2me | solution 1 for LateralTheory.E.StalkOfAlgebra.stalk_of_smoothAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:44.776642+00:00
-- url     : https://prove2.me/submissions/097a70b4-a134-485f-a6f2-7f383c4924ad

import Definitions.hex_c4.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmooth1Of
import Definitions.hex_82.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkOfAlgOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.StalkOfAlgebra
namespace LateralTheory.E.StalkOfAlgebra
theorem _root_.solution {R A : CommRingCat.{0}} (φ : R ⟶ A) (p : PrimeSpectrum A)
    (h : letI := φ.hom.toAlgebra; Algebra.IsSmoothAt R p.asIdeal) :
    ((Spec.map φ).stalkMap p).hom.FormallySmooth := by
  letI := φ.hom.toAlgebra
  let P := (p.comap φ.hom).asIdeal
  haveI : p.asIdeal.LiesOver P := ⟨rfl⟩
  letI := Localization.AtPrime.algebraOfLiesOver P p.asIdeal
  rw [RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (Scheme.arrowStalkMapSpecIso φ p)]
  have : Algebra.FormallySmooth (Localization.AtPrime P) (Localization.AtPrime p.asIdeal) :=
    (Algebra.FormallySmooth.iff_restrictScalars (R := R) (A := Localization.AtPrime P)).mp h
  exact this
end LateralTheory.E.StalkOfAlgebra
