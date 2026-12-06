-- Prove2me | Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:58:06.961834+00:00
-- url     : https://prove2.me/theorems/02ded113-3543-5285-b6fb-a0af547ac9e7
-- title:
--   Exists Unique Levi Element
-- statement:
--   Definitions and structural lemmas for Exists Unique Levi Element, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueLeviElement.lean

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.PlaneLeviExt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Plane
variable {d d₁ : ℕ}
def twoCols (H' : Plane E d d₁) : Matrix (Fin d) (Fin 2) E := Matrix.of fun i k => ![H'.x i, H'.y i] k
def frame (H' : Plane E d d₁) : Matrix (Fin d) (Fin d₁ ⊕ Fin 2) E := Matrix.fromCols H'.ι (twoCols H')
def hyp : Matrix (Fin 2) (Fin 2) E := !![0, 1; -1, 0]
def num (hd : d = d₁ + 2) : Fin d₁ ⊕ Fin 2 ≃ Fin d := finSumFinEquiv.trans (finCongr hd.symm)
def sq (hd : d = d₁ + 2) (H' : Plane E d d₁) : Matrix (Fin d) (Fin d) E := (frame H').submatrix id (num hd).symm
def coframe (hd : d = d₁ + 2) (H' : Plane E d d₁) : Matrix (Fin d₁ ⊕ Fin 2) (Fin d) E :=
  (sq hd H')⁻¹.submatrix (num hd) id
end Plane
section Adelic
variable {d d₁ : ℕ}
def blk (g : Matrix (Fin d₁) (Fin d₁) (AE F E)) : Matrix (Fin d₁ ⊕ Fin 2) (Fin d₁ ⊕ Fin 2) (AE F E) :=
  Matrix.fromBlocks g 0 0 1
def leviM (hd : d = d₁ + 2) (H' : Plane E d d₁) (g : Matrix (Fin d₁) (Fin d₁) (AE F E)) :
    Matrix (Fin d) (Fin d) (AE F E) :=
  incM F (frame H') * blk g * incM F (coframe hd H')
variable {hd : d = d₁ + 2} {H' : Plane E d d₁}
end Adelic
end GlobalTheory.PlaneLeviExt


