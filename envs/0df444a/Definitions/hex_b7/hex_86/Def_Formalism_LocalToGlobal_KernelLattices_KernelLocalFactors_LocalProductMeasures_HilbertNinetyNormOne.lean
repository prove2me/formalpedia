-- Prove2me | Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
-- name    : Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T00:16:46.443555+00:00
-- url     : https://prove2.me/theorems/b7868631-9ab3-549e-8134-2519fa741d46
-- title:
--   Hilbert Ninety Norm One
-- statement:
--   Definitions and structural lemmas for Hilbert Ninety Norm One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HilbertNinetyNormOne.lean

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
section Det
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
end Det
section H90
end H90
section Bridge
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
end Bridge
end Formalism.L2.Ker


