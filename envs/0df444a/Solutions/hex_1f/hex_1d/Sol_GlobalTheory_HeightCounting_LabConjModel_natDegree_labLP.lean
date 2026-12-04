-- Prove2me | solution 1 for GlobalTheory.HeightCounting.LabConjModel.natDegree_labLP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:17:37.335483+00:00
-- url     : https://prove2.me/submissions/e9d409a5-29d5-409c-a824-2b1eb24924eb

import Mathlib
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LabConj
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LpUnrNegOneSpec
import Definitions.hex_f6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPlacesOverOfIsConjPl
import Theorems.hex_ff.hex_bc.Thm_GlobalTheory_HeightCounting_LabConjModel_mem_Ine_of_transport
import Theorems.hex_a0.hex_90.Thm_GlobalTheory_HeightCounting_LabConjModel_mem_placesOver_of_isConjPl
import Theorems.hex_f7.hex_32.Thm_GlobalTheory_TameLabels_normV_eq_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.LabConjModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host NumberField IsDedekindDomain Polynomial
open GlobalTheory.WeilDeligne Pointwise
namespace GlobalTheory.HeightCounting.LabConjModel
theorem _root_.solution {D : D7} {T : GlobalTheory.RowTie.WDTie D.nd D.naut} (hL : LabConj D T) (k v) (w : PlE D.host)
    (hw : IsConjPl D.host (D.naut.plGw k v) w) (a : D.naut.LP w) :
    (D.naut.items₂ k w a).natDegree = (T.e w a).lpTame.lpDim := by
  haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
  obtain ⟨c, γ, -, h2, h3, h4⟩ := hL k v w hw
  rw [h4 a]
  exact WD.natDegree_lab ⟨GlobalTheory.TameLabels.normV_eq_of_split (D.host.g_prime k) (D.nd.g_split k)
    (mem_placesOver_of_isConjPl hw (D.naut.plGw_over k v)),
    mem_Ine_of_transport c h2 h3 (D.ntypes.tg_mem k v), D.ntypes.teichC_inj k⟩ _
end GlobalTheory.HeightCounting.LabConjModel
