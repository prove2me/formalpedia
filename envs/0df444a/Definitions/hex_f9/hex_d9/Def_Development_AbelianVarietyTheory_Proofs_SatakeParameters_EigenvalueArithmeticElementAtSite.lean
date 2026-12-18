-- Prove2me | Definitions.hex_f9.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueArithmeticElementAtSite
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenvalueArithmeticElementAtSite
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-17T22:40:49.479016+00:00
-- url     : https://prove2.me/theorems/f9d9aaca-6a0f-5ea8-b50e-7544f677e876
-- title:
--   Eigenvalue Arithmetic Element At Site
-- statement:
--   Definitions and structural lemmas for Eigenvalue Arithmetic Element At Site, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EigenvalueArithmeticElementAtSite.lean

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToMatrixCoMulSymm
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KapGEqCharInf
import Definitions.hex_a4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LenSmulTup
import Definitions.hex_5d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsUnitDetFrameMatrixOfCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
end


