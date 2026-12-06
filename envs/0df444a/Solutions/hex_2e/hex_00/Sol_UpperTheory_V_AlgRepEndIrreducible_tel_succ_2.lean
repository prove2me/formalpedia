-- Prove2me | solution 2 for UpperTheory.V.AlgRepEndIrreducible.tel_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T17:46:53.421752+00:00
-- url     : https://prove2.me/submissions/e3bb595c-a4fb-4bcf-91a2-62e980fd57a3

import Mathlib
import Definitions.hex_b9.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_AlgInfCharIff
import Definitions.hex_b4.hex_8e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__WignerVanishingGL_a065ac49061e0780
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_5d.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WignerHighestWeights_IsAlgIsoRefl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open UpperTheory UpperTheory.V UpperTheory.V.AlgRepEndIrreducible
variable {X M : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup M] [Module ℂ M]
namespace UpperTheory.V.AlgRepEndIrreducible
theorem _root_.solution {n : ℕ} (a b : Fin (n + 1) → X →ₗ[ℂ] Module.End ℂ M) (f : X →ₗ[ℂ] M) (x : Fin (n + 1) → X) :
    tel (n + 1) a b f x =
      a 0 (x 0) (tel n (Fin.tail a) (Fin.tail b) f (Fin.tail x)) + rp n (Fin.tail b) (Fin.tail x) (f (x 0)) := rfl
end UpperTheory.V.AlgRepEndIrreducible
