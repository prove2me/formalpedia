-- Prove2me | Definitions.hex_42.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalThetaPolynomialData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalThetaPolynomialData
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T05:07:07.818234+00:00
-- url     : https://prove2.me/theorems/42c8cd2a-0e8c-5e5b-9ac5-4a4bde8e7464
-- title:
--   Maximal Theta Polynomial Data
-- statement:
--   Definitions and structural lemmas for Maximal Theta Polynomial Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalThetaPolynomialData.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocleStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingLocalStatement
import Definitions.hex_f1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingGlobalStatement
import Definitions.hex_1a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingArchimedeanStatement
import Definitions.hex_be.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.ThKLocSS
end GlobalTheory.ThKLocSS
end


