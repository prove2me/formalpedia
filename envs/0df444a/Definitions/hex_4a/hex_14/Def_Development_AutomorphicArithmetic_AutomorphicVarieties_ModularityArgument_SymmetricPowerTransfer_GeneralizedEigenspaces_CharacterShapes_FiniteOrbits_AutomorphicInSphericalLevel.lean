-- Prove2me | Definitions.hex_4a.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_AutomorphicInSphericalLevel
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_AutomorphicInSphericalLevel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T15:47:52.775274+00:00
-- url     : https://prove2.me/theorems/4a146439-31f6-56c1-a95a-41efca12a42f
-- title:
--   Automorphic In Spherical Level
-- statement:
--   Definitions and structural lemmas for Automorphic In Spherical Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GeneralizedEigenspaces/CharacterShapes/FiniteOrbits/AutomorphicInSphericalLevel.lean

import Definitions.hex_cc.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_HodgeTateFromSandwich
import Definitions.hex_a9.hex_bd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_Translate
import Definitions.hex_a2.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_ExpoMap
import Definitions.hex_ce.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_ProdEig
import Definitions.hex_e3.hex_82.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_FinOrbSub
import Definitions.hex_42.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_HomTrivialOnDetOne
import Definitions.hex_76.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_DcBasic
import Definitions.hex_81.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_CharacterShapes_FiniteOrbits_OutInvMulMem
import Definitions.hex_93.hex_eb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GeneralizedEigenspaces_GlobalRationalGL_IntegralConjugation_UaFacts
import Definitions.hex_e1.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_IndexNeZero
import Theorems.hex_b7.hex_66.Thm_Formalism_L2_Col_IsUnifW_irreducible
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_70.hex_8f.Thm_GlobalTheory_Published_AdmissibleClosure_irreducible
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_SplitFlip_IsUnif_irreducible
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.SmGL Formalism.BasicNotions UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory.V.W (Plc Lp)
open UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob UpperTheory.V.Z.Sym.Sig UpperTheory.V.Z.Sym.So UpperTheory.V.Z.Sym.Dict UpperTheory.V.Z.Sym.Dict.Br
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace UpperTheory.V.Z.Sym.So
end UpperTheory.V.Z.Sym.So
namespace UpperTheory.V.Z.Sym.So
end UpperTheory.V.Z.Sym.So
namespace UpperTheory.V.Z.Sym.So
end UpperTheory.V.Z.Sym.So
namespace UpperTheory.V.Z.Sym.So
end UpperTheory.V.Z.Sym.So
namespace UpperTheory.V.Z.Sym.So
end UpperTheory.V.Z.Sym.So
namespace UpperTheory.V.Z.Sym.So
end UpperTheory.V.Z.Sym.So
namespace UpperTheory.V.Z.Sym.So
section
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {B : Bridge L} (hB : B.Ok) (T : Spl B) (S : Finset (Plc L))
    (VL : ∀ w : Plc L, Lev (Kw w)) (A : SD B.Δ) (hA : A.Ok) (hF : Fit T S VL A)
include hB hA hF
set_option allowUnsafeReducibility true in
attribute [local irreducible] cv Kv Ov DX KD RP SA Lsq
end
end UpperTheory.V.Z.Sym.So
set_option allowUnsafeReducibility true in
attribute [local irreducible] cv Kv Ov DX KD RP SA Lsq
end


