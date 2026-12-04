-- Prove2me | solution 1 for GroundTheory.Global.ideleSymbol_finiteEmbedding_eq_arithFrobAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:47:31.892474+00:00
-- url     : https://prove2.me/submissions/31547f6c-24bf-433b-9d48-89b2f56a14f8

import Mathlib
import Definitions.hex_68.hex_35.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialLocal
import Definitions.hex_68.hex_85.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeIdeleNormLeKerIdeleSymbol
import Definitions.hex_ac.hex_c1.Def_GroundTheory_GlobalFields_CompletionAtPlace_Inertia
import Definitions.hex_b6.hex_a0.Def_GroundTheory_LocalFields_MaximalUnramifiedIntegers
import Definitions.hex_68.hex_ab.Def_GroundTheory_LocalFields_TameExtension
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Theorems.hex_ed.hex_84.Thm_GroundTheory_Global_localSymbol_eq_arithFrobAt
import Theorems.hex_5c.hex_1d.Thm_GroundTheory_Global_ideleSymbol_finiteEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.ideleSymbol_finiteEmbedding



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [IsMulCommutative (L ≃ₐ[K] L)]
  (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global
theorem _root_.solution (he : w.asIdeal.ramificationIdx (𝓞 K) = 1)
    {π : (v.adicCompletion K)ˣ} (hπ : ord (π : v.adicCompletion K) = 1) :
    ideleSymbol K L (IdeleGroup.finiteEmbedding v π) = arithFrobAt (𝓞 K) Gal(L/K) w.asIdeal := by
  rw [ideleSymbol_finiteEmbedding, localSymbol_eq_arithFrobAt v w he hπ]
end GroundTheory.Global
