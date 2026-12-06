-- Prove2me | Definitions.hex_9b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicFundamentalDomainHaarSecond
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicFundamentalDomainHaarSecond
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T07:18:50.323748+00:00
-- url     : https://prove2.me/theorems/9bbbaa7e-5d05-5acf-b670-182f3d610a69
-- title:
--   Anisotropic Fundamental Domain Haar Second
-- statement:
--   Definitions and structural lemmas for Anisotropic Fundamental Domain Haar Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicFundamentalDomainHaarSecond.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_dc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicDoubleCosetFinite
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
noncomputable section
namespace GlobalTheory.ThK.DefCovol
open scoped Pointwise
end GlobalTheory.ThK.DefCovol
end


