-- Prove2me | Definitions.hex_b2.hex_99.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
-- name    : Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_ContinuousFinId
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T10:26:40.076832+00:00
-- url     : https://prove2.me/theorems/b299d5ac-b77a-583b-93fb-5be472d4fb72
-- title:
--   Continuous Fin Id
-- statement:
--   Definitions and structural lemmas for Continuous Fin Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/ContinuousFinId.lean

import Definitions.hex_7a.hex_cb.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfFree
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_8a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdditiveCharConductorExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.KCo
open NumberField IsDedekindDomain GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Filter Topology
open Formalism.L2.Host (IsUnitAt atFin)
open Neutral.B1 (Ideles localIdele)
open scoped Pointwise TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (F E) in

def finId : Ideles E →* (AF F ⊗[F] E)ˣ :=
  (ofFinIdele F E).comp ((Units.map (finAdEquiv F E).symm.toRingHom.toMonoidHom).comp
    (Units.map (RingHom.snd (InfiniteAdeleRing E) (FiniteAdeleRing (𝓞 E) E)).toMonoidHom))
def finPr (x : Eˣ) : Ideles E :=
  Units.map (M := E) { toFun := fun y => ((1 : InfiniteAdeleRing E), algebraMap E (FiniteAdeleRing (𝓞 E) E) y)
                       map_one' := Prod.ext rfl (map_one _)
                       map_mul' := fun a b => Prod.ext (mul_one 1).symm (map_mul _ a b) } x
end PositivityTheory.KCo


