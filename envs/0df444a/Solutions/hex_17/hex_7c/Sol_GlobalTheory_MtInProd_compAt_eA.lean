-- Prove2me | solution 1 for GlobalTheory.MtInProd.compAt_eA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:09:40.456475+00:00
-- url     : https://prove2.me/submissions/63443a71-f69b-4a7f-af8b-5c4b4b287613

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProdLevelStdFrameTwoBlockUnipotentLevel
import Theorems.hex_97.hex_22.Thm_GlobalTheory_MtInProd_idemF_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtInProd
open ReciprocityTheory.Aut
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
open Classical
namespace GlobalTheory.MtInProd
theorem _root_.solution (w v : HeightOneSpectrum (𝓞 (maximalRealSubfield L))) :
    compAt L w (eA L v) = if w = v then 1 else 0 := by
  have : compAt L w (eA L v) = (1 : L) ⊗ₜ[maximalRealSubfield L] ((idemF (L := L) v) w) := rfl
  rw [this, idemF_apply]
  split_ifs
  · rfl
  · exact TensorProduct.tmul_zero _ _
end GlobalTheory.MtInProd
