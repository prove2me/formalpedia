-- Prove2me | solution 1 for GlobalTheory.OverCompare.coe_partOf_prPbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:18:32.707631+00:00
-- url     : https://prove2.me/submissions/2a1e5c05-4f7e-4965-ace5-2df874dafebf

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
import Theorems.hex_de.hex_ee.Thm_GlobalTheory_OverCompare_mem_partOf
import Theorems.hex_4c.hex_51.Thm_GlobalTheory_OverCompare_sur_prPbar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {n : Type}
variable {σ : E →ₐ[F] E}
  {s : E ⊗[F] v.adicCompletion F ≃+* v.adicCompletion F × v.adicCompletion F}
namespace GlobalTheory.OverCompare
theorem _root_.solution (hs : GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.IsSplitting σ v s)
    (Λ : Submodule (intV E v) (n → E ⊗[F] v.adicCompletion F)) :
    (GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.partOf (GlobalTheory.IndefiniteRowSideFullHecke.SplittingProjection.prPbar s) Λ : Set (n → v.adicCompletion F)) =
      GlobalTheory.IndefiniteRowSideFullHecke.OverPlaceIntegralForm.pr₂ s '' (Λ : Set _) :=
  Set.ext fun y => mem_partOf _ (sur_prPbar hs) Λ y
end GlobalTheory.OverCompare
