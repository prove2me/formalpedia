-- Prove2me | Definitions.hex_53.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKaehlerFormCongr
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKaehlerFormCongr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:58:27.945583+00:00
-- url     : https://prove2.me/theorems/5390a8ac-9891-53c3-bfa7-e561084cd6b0
-- title:
--   Is Kaehler Form Congr
-- statement:
--   Definitions and structural lemmas for Is Kaehler Form Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsKaehlerFormCongr.lean

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ae.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtAlgebraMap
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfIsGenerated
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Definitions.hex_1f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjCompatibleKaehlerForms
import Definitions.hex_ce.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullWIsConj
import Definitions.hex_e9.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AmpleNsmulStatement
import Definitions.hex_8e.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsArithmeticNefModelOfAmpleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
namespace GlobalTheory.AmpleKaehler
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
variable {σ : F →+* ℂ} {Δ : Y.Dv} {m : Var.Met Y σ Δ} {L : LB Y.X} {r : L.ι → Y.Fnˣ} {ψ : Weight Y.str σ L}
end GlobalTheory.AmpleKaehler
namespace GlobalTheory.AmpleKaehler
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
end GlobalTheory.AmpleKaehler


