-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.stab_cv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:23:52.861723+00:00
-- url     : https://prove2.me/submissions/b61a0be5-a277-409f-883d-616d3cf6ab90

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_66.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_IntegralStabilizers_FinGStab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
open NumberField IsDedekindDomain Matrix Loc
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution (v : Pl F) (N : 𝓞 F) : cv v (N : F) ∈ v.adicCompletionIntegers F :=
  HeightOneSpectrum.coe_mem_adicCompletionIntegers v N
end UpperTheory.V.Z.Sym.Glob
