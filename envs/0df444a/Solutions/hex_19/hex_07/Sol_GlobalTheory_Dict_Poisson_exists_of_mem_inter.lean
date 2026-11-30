-- Prove2me | solution 1 for GlobalTheory.Dict.Poisson.exists_of_mem_inter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:45:33.28626+00:00
-- url     : https://prove2.me/submissions/c72bfa0d-ec3f-4d0b-92d7-d66d9a3a7cb7

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints
import Theorems.hex_e8.hex_f5.Thm_GlobalTheory_Dict_Poisson_exists_of_mem_span_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Poisson
variable {O V : Type} [CommRing O] [AddCommGroup V] [Module O V] {P Q : Ideal O} {M : ℕ}
namespace GlobalTheory.Dict.Poisson
theorem _root_.solution (h : Q * P = Ideal.span {(M : O)}) (hc : Q ⊔ P = ⊤)
    {B : Submodule O V} {x : V} (hx : x ∈ P • B) (hx' : x ∈ Q • B) : ∃ u ∈ B, x = M • u := by
  have h1 : (1 : O) ∈ Q ⊔ P := by rw [hc]; exact Submodule.mem_top
  obtain ⟨q, hq, p, hp, hqp⟩ := Submodule.mem_sup.1 h1
  have hq' : q • x ∈ Ideal.span {(M : O)} • B := by
    rw [← h, Submodule.mul_smul]; exact Submodule.smul_mem_smul hq hx
  have hp' : p • x ∈ Ideal.span {(M : O)} • B := by
    rw [← h, mul_comm Q P, Submodule.mul_smul]; exact Submodule.smul_mem_smul hp hx'
  have hs := add_mem hq' hp'
  rw [← add_smul, hqp, one_smul] at hs
  exact exists_of_mem_span_smul hs
end GlobalTheory.Dict.Poisson
