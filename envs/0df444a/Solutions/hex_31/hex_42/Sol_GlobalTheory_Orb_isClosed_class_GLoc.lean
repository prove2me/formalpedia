-- Prove2me | solution 1 for GlobalTheory.Orb.isClosed_class_GLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:29:59.920381+00:00
-- url     : https://prove2.me/submissions/6d7b5cb8-8676-45d4-8014-5f31a9bf3f97

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Theorems.hex_5f.hex_de.Thm_GlobalTheory_Orb_isClosed_class_HA
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {m : ℕ} {J : Matrix (Fin m) (Fin m) E}
namespace GlobalTheory.Orb
theorem _root_.solution (h : IsCMExt F E σ) (hJ : IsHermND σ J) {v : HeightOneSpectrum (𝓞 F)} {g : GLoc σ J v}
    (hg : IsRegSS (matHom _ σ J g).1) : IsClosed (range fun x : GLoc σ J v => x⁻¹ * g * x) :=
  letI : NontriviallyNormedField (Fv F v) := Valued.toNontriviallyNormedField _ _
  isClosed_class_HA h hJ (Fv F v) hg
end GlobalTheory.Orb
