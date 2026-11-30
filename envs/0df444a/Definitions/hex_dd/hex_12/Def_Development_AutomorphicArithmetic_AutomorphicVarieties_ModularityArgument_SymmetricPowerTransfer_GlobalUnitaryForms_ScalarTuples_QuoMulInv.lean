-- Prove2me | Definitions.hex_dd.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_QuoMulInv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_QuoMulInv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T18:42:37.937387+00:00
-- url     : https://prove2.me/theorems/dd12f708-4143-5c94-8c63-78340d4c34f4
-- title:
--   Quo Mul Inv
-- statement:
--   Definitions and structural lemmas for Quo Mul Inv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/QuoMulInv.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_46.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_ModelMap
import Definitions.hex_39.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_ExistsUnitOneAddGenerator
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
import Definitions.hex_48.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_SplitUnitElements_HermAdj
import Definitions.hex_23.hex_22.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_OfEMulStar
import Definitions.hex_f8.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_DatForm
import Definitions.hex_68.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_DatLam
import Definitions.hex_d2.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NormEx
import Definitions.hex_d1.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_HsNE
import Definitions.hex_6a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_NonsqMul
import Definitions.hex_02.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WCard
import Definitions.hex_18.hex_96.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_Descent
import Theorems.hex_7f.hex_d9.Thm_UpperTheory_V_Z_Sym_Loc_One_lat
import Theorems.hex_f9.hex_66.Thm_UpperTheory_V_Z_Sym_Loc_PK_Gen1_lat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra NumberField IsDedekindDomain UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Glob
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob.GP
section Alg
variable {K : Type} [Field K] {Δ τ : K}
end Alg
section Lat
variable {O : Type} [CommRing O] {K : Type} [Field K] [Algebra O K] {Δ τ : K}
variable (O) in

def IB (x : EL Δ τ) : Prop := IsInt O x.re ∧ IsInt O x.im
variable (O Δ τ) in

def lat : Set (Sp Δ τ) := {x | IsInt O x.1 ∧ IB O x.2}
variable [IsDomain O] [IsDiscreteValuationRing O]
end Lat
section Elmap
variable {K K' : Type} [Field K] [Field K']
end Elmap
section Int
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ : K}
end Int
section Global
variable {F : Type} [Field F] [NumberField F]
end Global
end UpperTheory.V.Z.Sym.Glob.GP


