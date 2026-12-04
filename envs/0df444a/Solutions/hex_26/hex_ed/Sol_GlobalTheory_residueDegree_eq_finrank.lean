-- Prove2me | solution 1 for GlobalTheory.residueDegree_eq_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:04:29.369399+00:00
-- url     : https://prove2.me/submissions/f7af22a4-60d4-47e3-b9e4-b498391d03b3

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
open GlobalTheory
variable {X : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ Sp k)
namespace GlobalTheory
theorem _root_.solution (x : X) :
    f.residueDegree x =
      letI := algebraΓOfHom f
      letI := residueFieldAlgebraOver k x
      Module.finrank k (X.residueField x) := by
  letI := algebraΓOfHom f
  letI := residueFieldAlgebraOver k x
  letI := (f.residueFieldMap x).hom.toAlgebra
  let φ : k →+* (Sp k).residueField (f x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (Sp k).Γevaluation (f x)).hom
  have hφ : Function.Surjective φ := by
    have : Subsingleton (Sp k) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
    intro a
    obtain ⟨b, rfl⟩ := (Sp k).residue_surjective _ a
    obtain ⟨U, hU, c, rfl⟩ := (Sp k).presheaf.exists_germ_eq b
    obtain rfl : U = ⊤ := top_le_iff.1 fun y _ => Subsingleton.elim (f x) y ▸ hU
    obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2 c
    exact ⟨r, rfl⟩
  refine (Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective φ ⟨φ.injective, hφ⟩)
    (RingEquiv.refl (X.residueField x)) (RingHom.ext fun r => ?_)).symm
  exact Scheme.Γevaluation_naturality_apply f x _
end GlobalTheory
