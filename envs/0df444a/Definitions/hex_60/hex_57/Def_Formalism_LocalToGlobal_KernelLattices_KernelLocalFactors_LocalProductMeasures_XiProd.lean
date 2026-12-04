-- Prove2me | Definitions.hex_60.hex_57.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_XiProd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:52:33.909182+00:00
-- url     : https://prove2.me/theorems/60571565-4129-5057-b62b-65da51598789
-- title:
--   Xi Prod
-- statement:
--   Definitions and structural lemmas for Xi Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/XiProd.lean

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Ker
open Formalism.L2.DIV Formalism.UG
section XP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def xpJ (d : FiniteAdeleRing (𝓞 F) F) (a : E) : AfE F E := a ⊗ₜ[F] d + (1 : E) ⊗ₜ[F] (1 - d)
def xpE (T : Finset (HeightOneSpectrum (𝓞 F))) : FiniteAdeleRing (𝓞 F) F := ∑ v ∈ T, Formalism.L2.G.sgl F v 1
end XP
end Formalism.L2.Ker


