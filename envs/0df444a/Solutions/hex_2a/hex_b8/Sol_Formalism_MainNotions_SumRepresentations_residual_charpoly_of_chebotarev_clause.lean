-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.residual_charpoly_of_chebotarev_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:21:51.695001+00:00
-- url     : https://prove2.me/submissions/3ecbbe1b-ae32-428e-84a8-43df83a5db06

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_ba.hex_37.Thm_Formalism_IrreducibleCountingLemmas_Z_third_reduction_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (i : N.Loc) (r : N.X i → (G H.E N.Om →* GL (Fin R.nV) (N.O i)))
    (h : At.G1 N i r) (x y : N.X i) (g : G H.E N.Om) :
    ((redRep N i (r x) g : GL (Fin R.nV) (IsLocalRing.ResidueField (N.O i))) :
        Matrix (Fin R.nV) (Fin R.nV) (IsLocalRing.ResidueField (N.O i))).charpoly =
      ((redRep N i (r y) g : GL (Fin R.nV) (IsLocalRing.ResidueField (N.O i))) :
        Matrix (Fin R.nV) (Fin R.nV) (IsLocalRing.ResidueField (N.O i))).charpoly :=
  (Formalism.IrreducibleCountingLemmas.Z.third_reduction_holds (N.O i) (N.X i) (N.T i) (N.T_local i) (G H.E N.Om) R.nV
    (fun x g => ((r x g : GL (Fin R.nV) (N.O i)) : Matrix (Fin R.nV) (Fin R.nV) (N.O i)))
    (fun g j => by
      obtain ⟨f, hf⟩ := h g j
      have : (fun x => (Matrix.charpolyRev ((r x g : GL (Fin R.nV) (N.O i)) :
          Matrix (Fin R.nV) (Fin R.nV) (N.O i))).coeff j) = (f : N.X i → N.O i) := by
        funext x
        exact (hf x).symm
      rw [this]
      exact f.2) x y g).2
end Formalism.MainNotions.SumRepresentations
