-- Prove2me | Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpan
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T14:28:51.160776+00:00
-- url     : https://prove2.me/theorems/dfd594f4-e7e5-5551-ba5f-79de9d5c7d55
-- title:
--   Exists Pow Eq Span
-- statement:
--   Definitions and structural lemmas for Exists Pow Eq Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPowEqSpan.lean

import Mathlib
import Definitions.hex_c2.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdLawAtOfSteps
import Definitions.hex_80.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfFibres
import Definitions.hex_bf.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TrueColumnChoicesHeckeCharReferenceEqOne
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Theorems.hex_e5.hex_e4.Thm_GlobalTheory_Mem_Col2_afIso_tmul_one
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.TwU.MuUnr
end GlobalTheory.TwU.MuUnr
namespace GlobalTheory.TwU.MuUnr
open GlobalTheory.Mem.Col2 (afIso afIso_tmul_one mem_rInt_iff)
end GlobalTheory.TwU.MuUnr
namespace GlobalTheory.TwU.MuUnr
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
end GlobalTheory.TwU.MuUnr
namespace GlobalTheory.TwU
open GlobalTheory.Mem.Col2 (afIso afIso_tmul_one mem_rInt_iff)
open GlobalTheory.TwU.MuUnr
end GlobalTheory.TwU


