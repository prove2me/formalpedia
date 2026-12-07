-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LFUDom.coe_rowRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:08:26.169257+00:00
-- url     : https://prove2.me/submissions/3917feb5-3c86-4b54-b507-3c757ed669a2

import Mathlib
import Definitions.hex_ab.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_UBranch
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFUDom
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.LFUDom
theorem _root_.solution (i j : ℕ) (c : Fin j → 𝓀[F]) :
    (rowRep i j c : Matrix (Fin 2) (Fin 2) F) =
      !![(GLnLocal.uniformizer F : F) ^ i, digitSum F j c; 0, (GLnLocal.uniformizer F : F) ^ j] :=
  rfl
end GlobalTheory.CompanionTheory.LFUDom
