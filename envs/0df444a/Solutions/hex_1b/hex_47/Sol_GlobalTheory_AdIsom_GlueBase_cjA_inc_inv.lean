-- Prove2me | solution 1 for GlobalTheory.AdIsom.GlueBase.cjA_inc_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:24:32.748482+00:00
-- url     : https://prove2.me/submissions/f08d8b38-12db-4797-bff4-3f594c30f3f9

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsGlueBaseDataOfIsAdelicGlueVector
import Theorems.hex_37.hex_18.Thm_GlobalTheory_AdIsom_cjA_inc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.DIV (Pl)
open Formalism.IndefR.Lev (EAf)
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdIsom GlobalTheory.AdIsom.GlueBase
open GlobalTheory.IdemSupport (cP)
variable {D : D7}
theorem solution (u : D.what₂.Word) : cjA D (inc D (Tu D u)⁻¹) = inc D (Tu D u)⁻¹ := by
  rw [cjA_inc]
  congr 1
  simp [Tu, star_inv₀]
