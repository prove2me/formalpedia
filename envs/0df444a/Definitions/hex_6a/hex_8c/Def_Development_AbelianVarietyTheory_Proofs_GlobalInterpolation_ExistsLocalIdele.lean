-- Prove2me | Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLocalIdele
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:36:55.00704+00:00
-- url     : https://prove2.me/theorems/6a8c63f7-a967-5fb9-8345-5462bd789293
-- title:
--   Exists Local Idele
-- statement:
--   Definitions and structural lemmas for Exists Local Idele, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsLocalIdele.lean

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_IndexExponentDegree
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Ker
open TensorProduct Formalism.UG Formalism.UG.P
noncomputable section
namespace GlobalTheory.UnifConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section
variable (ι : AfE F E ≃+* FiniteAdeleRing (𝓞 E) E) (h1 : ∀ x : E, ι (x ⊗ₜ[F] 1) = algebraMap E _ x)
  (h2 : ∀ y, y ∈ RInt F E ↔ ∀ P : HeightOneSpectrum (𝓞 E), Valued.v (ι y P) ≤ 1)
  (h3 : ∀ (v : HeightOneSpectrum (𝓞 F)) (y : (AfE F E)ˣ),
    y ∈ Formalism.L2.DIV.suppAt E v ↔ ∀ P : HeightOneSpectrum (𝓞 E), P.under (𝓞 F) ≠ v → ι (y : AfE F E) P = 1)
end
end GlobalTheory.UnifConj


