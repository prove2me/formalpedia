-- Prove2me | solution 1 for GlobalTheory.PendOf.CenEig.onMt_mem_typeSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:38.488103+00:00
-- url     : https://prove2.me/submissions/6d1a9b6e-ffc8-412e-90b3-a29a55eed013

import Mathlib
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_4a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypeSpaceProjectionEigenOfLocalisedFormsSection
import Definitions.hex_e8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemHeckeEigOfImageMovedByCentre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf Formalism.MainNotions.PairedCharacterCondition
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PendOf GlobalTheory.PendOf.CenEig
namespace GlobalTheory.PendOf.CenEig
theorem _root_.solution (D : D7) (i : D.nd.Loc) (hC : OnMtPreservesTypeV D) (c : MonoidAlgebra ℂ (G0g D.nd))
    (o : Option (D.nd.X i)) (F : D.what₂.Mt (D.nd.mu i) (D.nd.j i)) (hF : F ∈ typeSum D i o) :
    D.ntypes.onMt (D.nd.mu i) (D.nd.j i) c F ∈ typeSum D i o := by
  have h : typeSum D i o ≤ (typeSum D i o).comap (D.ntypes.onMt (D.nd.mu i) (D.nd.j i) c) := by
    refine iSup₂_le fun P hP G hG => ?_
    exact (le_biSup (D.naut.typeV i) hP : D.naut.typeV i P ≤ typeSum D i o) (hC i P c G hG)
  exact h hF
end GlobalTheory.PendOf.CenEig
