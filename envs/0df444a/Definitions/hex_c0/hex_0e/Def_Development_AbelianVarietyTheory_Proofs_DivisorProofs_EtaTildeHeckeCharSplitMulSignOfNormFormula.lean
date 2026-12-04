-- Prove2me | Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T07:58:16.607652+00:00
-- url     : https://prove2.me/theorems/c00e35f7-5859-55ea-b94e-15cfdd5569ab
-- title:
--   Eta Tilde Hecke Char Split Mul Sign Of Norm Formula
-- statement:
--   Definitions and structural lemmas for Eta Tilde Hecke Char Split Mul Sign Of Norm Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaTildeHeckeCharSplitMulSignOfNormFormula.lean

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
import Theorems.hex_80.hex_de.Thm_GlobalTheory_SplitScalar_finPart_realIdem
import Theorems.hex_23.hex_96.Thm_GlobalTheory_SplitScalar_realIdem_mul_of_fin
import Theorems.hex_e9.hex_dd.Thm_GlobalTheory_SplitScalar_realIdem_mul_of_real
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
namespace GlobalTheory.EtaProduct
section Abstract
variable {E : Type} [Field E] [NumberField E]
end Abstract
section General
end General
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.JoinChr
open GlobalTheory.WeilParts GlobalTheory.RatAut GlobalTheory.SplitScalar GlobalTheory.InertTrivial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem half_facts {ε : AE D} (hε : IsHalfIdem D ε) :
    (ε + cA D ε) * (ε + cA D ε) = ε + cA D ε ∧ realIdem D * realIdem D = realIdem D ∧ realIdem D * (ε + cA D ε) = 0 ∧
      infPart D (ε + cA D ε) = 0 ∧ cA D (ε + cA D ε) = ε + cA D ε := by
  obtain ⟨h1, h2, h3, -, -⟩ := hε
  have h1' : cA D ε * cA D ε = cA D ε := by rw [← RingHom.map_mul, h1]
  have h4 : infPart D (ε + cA D ε) = 0 := by
    rw [RingHom.map_add, GlobalTheory.PlaceIdem.infPart_cA, h3, RingHom.map_zero, add_zero]
  refine ⟨by linear_combination h1 + h1' + 2 * h2, realIdem_mul_of_real finPart_realIdem, realIdem_mul_of_fin h4, h4, ?_⟩
  rw [RingHom.map_add, GlobalTheory.DualPairCheck.cA_cA, add_comm]
theorem inert_idem {ε : AE D} (hε : IsHalfIdem D ε) :
    (1 - realIdem D - (ε + cA D ε)) * (1 - realIdem D - (ε + cA D ε)) = 1 - realIdem D - (ε + cA D ε) := by
  obtain ⟨h1, h2, h3, -, -⟩ := half_facts hε
  linear_combination h1 + h2 + 2 * h3
def inertChar (η : (AE D)ˣ →* Circle) {ε : AE D} (hε : IsHalfIdem D ε) : (AE D)ˣ →* Circle :=
  η.comp (proj _ (inert_idem hε))
end GlobalTheory.EtaProduct
end


