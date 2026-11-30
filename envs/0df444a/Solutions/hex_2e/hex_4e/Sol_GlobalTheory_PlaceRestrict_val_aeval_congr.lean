-- Prove2me | solution 1 for GlobalTheory.PlaceRestrict.val_aeval_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:07:45.508104+00:00
-- url     : https://prove2.me/submissions/396c799b-c0b4-4706-af88-b30bf859ae25

import Mathlib
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_6f.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HPlaces
import Definitions.hex_60.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_WeakApprox
import Definitions.hex_6b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AlgebraicCurves_PlacesRestrictInjective
import Theorems.hex_f0.hex_eb.Thm_GlobalTheory_PlaceRestrict_val_aeval_eq_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.T0 IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.PlaceRestrict
open ReciprocityTheory.ChartRestriction.G.T0.ValuationResidueLemmas
namespace GlobalTheory.PlaceRestrict
theorem _root_.solution {Ω U σ : Type} [Field Ω] [Field U] [Algebra Ω U]
    (w w' : AddValuation U (WithTop ℤ)) (t : σ → U) (ht : ∀ s, t s ∈ vRing w)
    (hind : letI := ReciprocityTheory.MultiplicativeHeights.residueAlgebra (vRing w) (algebraMap Ω U)
      AlgebraicIndependent (ResidueField ((vRing w).comap (algebraMap Ω U)))
        (fun s => residue (vRing w) ⟨t s, ht s⟩))
    (ht' : ∀ s, t s ∈ vRing w')
    (hind' : letI := ReciprocityTheory.MultiplicativeHeights.residueAlgebra (vRing w') (algebraMap Ω U)
      AlgebraicIndependent (ResidueField ((vRing w').comap (algebraMap Ω U)))
        (fun s => residue (vRing w') ⟨t s, ht' s⟩))
    (hres : ∀ x : Ω, w (algebraMap Ω U x) = w' (algebraMap Ω U x))
    (P : MvPolynomial σ Ω) : w (MvPolynomial.aeval t P) = w' (MvPolynomial.aeval t P) := by
  classical
  by_cases hP : P = 0
  · subst hP; simp
  have hne : P.support.Nonempty := by
    obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.mp hP
    exact ⟨β, MvPolynomial.mem_support_iff.mpr hβ⟩
  obtain ⟨α, hα, hmin⟩ := P.support.exists_min_image (fun β => w (algebraMap Ω U (P.coeff β))) hne
  rw [val_aeval_eq_coeff w t ht hind P α hα hmin, val_aeval_eq_coeff w' t ht' hind' P α hα
    (fun β hβ => by rw [← hres, ← hres]; exact hmin β hβ), hres]
end GlobalTheory.PlaceRestrict
