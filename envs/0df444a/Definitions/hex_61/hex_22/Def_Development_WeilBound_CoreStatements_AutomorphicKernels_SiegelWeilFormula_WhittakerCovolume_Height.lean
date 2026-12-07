-- Prove2me | Definitions.hex_61.hex_22.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_Height
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_Height
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:20:28.216225+00:00
-- url     : https://prove2.me/theorems/6122f6a2-6825-526e-8b0a-163270ca33de
-- title:
--   Height
-- statement:
--   Definitions and structural lemmas for Height, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerCovolume/Height.lean

import Definitions.hex_d1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerCovolume_InFrameForm
import Definitions.hex_eb.hex_40.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_VolImageMulVec
import Definitions.hex_cf.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_FinIndex
import Definitions.hex_c9.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_HeightLattices_EvLatLatO
import Definitions.hex_a8.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetSqNormEqHermitianBlockFormulaStatement
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.KWhit.Ht
open PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KWhit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
abbrev sgv (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) : v.adicCompletion F ⊗[F] E →+* v.adicCompletion F ⊗[F] E :=
  HeckeCharacterZeroLocus.SiegelWeilU.sigR (v.adicCompletion F) σ
def L1 (σ : E →ₐ[F] E) {n : ℕ} (t : GL (Fin n) (AE F E)) (v : HeightOneSpectrum (𝓞 F)) :
    AddSubgroup (Fin n → v.adicCompletion F ⊗[F] E) :=
  latM v ((t.1.map (compFin F E v)).map (sgv σ v))
def L2 (σ : E →ₐ[F] E) {n : ℕ} (u : GL (Fin n) (AE F E)) (η : E) (v : HeightOneSpectrum (𝓞 F)) :
    AddSubgroup (Fin n → v.adicCompletion F ⊗[F] E) :=
  latM v (((inclR (F := F) (v.adicCompletion F) η) • u.1.map (compFin F E v)).map (sgv σ v))
end PositivityTheory.SiegelWeilFormula.KWhit.Ht
end


