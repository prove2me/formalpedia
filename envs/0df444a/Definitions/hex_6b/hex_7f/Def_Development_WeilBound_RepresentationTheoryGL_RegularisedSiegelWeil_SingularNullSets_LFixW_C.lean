-- Prove2me | Definitions.hex_6b.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
-- name    : Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixW_C
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:44:59.643888+00:00
-- url     : https://prove2.me/theorems/6b7fda95-6259-514d-bb3e-d56835a007b7
-- title:
--   LFix W C
-- statement:
--   Definitions and structural lemmas for LFix W C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/SingularNullSets/LFixW_C.lean

import Definitions.hex_79.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LFixWB
import Definitions.hex_c9.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LIdemEx
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3f.hex_11.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_mul_single
import Theorems.hex_65.hex_56.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_single_ne
import Theorems.hex_59.hex_86.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_single_self
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped TensorProduct
open IsDedekindDomain NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU Filter
namespace PositivityTheory.Rg.Rsw.L.LFixW
section Gen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E]
theorem sgl_self (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v) : (singleV F v y) v = y :=
  GlobalTheory.CompanionTheory.PsiCondLoc.single_self v y
theorem sgl_ne (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v) {w : HeightOneSpectrum (𝓞 F)} (h : w ≠ v) :
    (singleV F v y) w = 0 :=
  GlobalTheory.CompanionTheory.PsiCondLoc.single_ne v y h
theorem sgl_mul (u : Af F) (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v) :
    u * singleV F v y = singleV F v (u v * y) :=
  GlobalTheory.CompanionTheory.PsiCondLoc.mul_single u v y
def iV (v : HeightOneSpectrum (𝓞 F)) : Fv F v →ₗ[F] AF F where
  toFun a := pairA F 0 (singleV F v a)
  map_add' a b := by
    refine Prod.ext (by show (0 : Ainf F) = 0 + 0; rw [add_zero]) (Subtype.ext (funext fun w => ?_))
    show (singleV F v (a + b)) w = (singleV F v a) w + (singleV F v b) w
    by_cases h : w = v
    · subst h; rw [sgl_self, sgl_self, sgl_self]
    · rw [sgl_ne v _ h, sgl_ne v _ h, sgl_ne v _ h,
        add_zero]
  map_smul' c a := by
    rw [Algebra.smul_def (A := AF F), RingHom.id_apply]
    refine Prod.ext (by show (0 : Ainf F) = _ * 0; rw [mul_zero]) ?_
    show singleV F v (c • a) = (algebraMap F (Af F) c) * singleV F v a
    rw [sgl_mul, Algebra.smul_def]
    rfl
variable (E) in

def plc (v : HeightOneSpectrum (𝓞 F)) : Fv F v ⊗[F] E →ₗ[F] AF F ⊗[F] E := TensorProduct.map (iV v) LinearMap.id
end Gen
section D
open Formalism.BasicNotions Formalism.L2.Theta GlobalTheory.StdUnn
variable {D : D7}
end D
end PositivityTheory.Rg.Rsw.L.LFixW
end


