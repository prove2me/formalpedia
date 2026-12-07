-- Prove2me | solution 1 for GlobalTheory.IntTerm.RecTerm.col_eq_of_Lam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:23:39.032113+00:00
-- url     : https://prove2.me/submissions/30f1c51a-d03a-49ca-8d40-2ea307790d6f

import Mathlib
import Definitions.hex_78.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoordinatesFlagVector
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_f2.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AlgebraMapGFEqGval
import Theorems.hex_71.hex_ab.Thm_GlobalTheory_IntPair_RedMap_ext
import Theorems.hex_4f.hex_60.Thm_GlobalTheory_IntPair_co_surjective
import Theorems.hex_e6.hex_af.Thm_GlobalTheory_IntPair_mem_latV
import Theorems.hex_03.hex_da.Thm_GlobalTheory_IntTerm_Col_existsUnique
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
import Theorems.hex_1c.hex_54.Thm_GlobalTheory_IntTerm_inS_one
import Theorems.hex_b1.hex_c2.Thm_GlobalTheory_IntTerm_isHermU_gram
import Theorems.hex_c2.hex_94.Thm_GlobalTheory_SA_IsComp_unique
import Theorems.hex_72.hex_55.Thm_GlobalTheory_SA_IsSig_unique
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_SgGlob_latMap_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntPair Formalism.BasicNotions
open Formalism.MainNotions.S (FlagG ZhatOM IsInCell ptMat)
open Formalism.MainNotions.S.Lat (LFlag hS Tu gS)
open GlobalTheory GlobalTheory.IntTerm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u u' : D.what₂.Word}
open GlobalTheory.IntTerm.RecTerm
variable (t : RecTerm D u u')
namespace GlobalTheory.IntTerm.RecTerm
theorem _root_.solution {u'' : D.what₂.Word} (t' : RecTerm D u u'') (h : t.abelian₂ = t'.abelian₂) : t.col = t'.col := by
  have e : t.lat = t'.lat := Submodule.ext (co_surjective.forall.2 fun x => by
    rw [← mem_latV, ← mem_latV]; exact SetLike.ext_iff.1 h x)
  exact (Col.existsUnique (isHermU_gram _).2 t.lat_mem).unique ⟨1, inS_one, latMap_one _⟩
    ⟨1, inS_one, (latMap_one _).trans e⟩
end GlobalTheory.IntTerm.RecTerm
