-- Prove2me | Definitions.hex_e4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AddCharIsIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AddCharIsIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:28:45.455872+00:00
-- url     : https://prove2.me/theorems/e4564c3f-5a3a-5c9f-97a3-43467911004d
-- title:
--   Add Char Is Integral
-- statement:
--   Definitions and structural lemmas for Add Char Is Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AddCharIsIntegral.lean

import Mathlib
import Definitions.hex_f1.hex_9d.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePsi
import Definitions.hex_84.hex_3a.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_ChiMemSubfield
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_fc.hex_f2.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWRec
import Definitions.hex_2c.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_FillInstRecEqWj
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Mem.AwayChar
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G NumberField IsDedekindDomain Formalism.UG Formalism.L2.Forms
open scoped TensorProduct
section Adelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
end Adelic
section Gen
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
end Gen
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.BasicNotions.factResChar
end GlobalTheory.Mem.AwayChar


