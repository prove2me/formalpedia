-- Prove2me | Definitions.hex_8b.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCompactOrbitFiniteDim
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataCompactOrbitFiniteDim
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-10T09:58:12.658584+00:00
-- url     : https://prove2.me/theorems/8bfeab82-611f-5a65-8a61-7a3d581e071b
-- title:
--   Polynomial Data Compact Orbit Finite Dim
-- statement:
--   Definitions and structural lemmas for Polynomial Data Compact Orbit Finite Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDataCompactOrbitFiniteDim.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizableApproximationStatement
import Definitions.hex_75.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumFiniteDimensionalOrbitStatement
import Definitions.hex_1f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLevelSubgroupClosedMul
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
noncomputable section
namespace GlobalTheory.PolLocFin
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {d : ℕ} {W : Spc F E d}
end GlobalTheory.PolLocFin
namespace GlobalTheory.PolLocFin
end GlobalTheory.PolLocFin


