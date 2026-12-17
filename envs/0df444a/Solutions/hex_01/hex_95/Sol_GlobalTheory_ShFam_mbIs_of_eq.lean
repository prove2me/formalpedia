-- Prove2me | solution 1 for GlobalTheory.ShFam.mbIs_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:43:47.396866+00:00
-- url     : https://prove2.me/submissions/18e6a160-0b00-4a55-bc74-06f1df5fc439

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Theorems.hex_6d.hex_ed.Thm_GlobalTheory_ShFam_isComb_mbarOf
import Theorems.hex_5c.hex_46.Thm_GlobalTheory_Mean4O_Setup_setB_eq
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg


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
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct
open GlobalTheory GlobalTheory.ShFam
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} (Φ : s.Flag)
variable {Φ} (hm : ∀ k, Mets (Φ.C k) (cxSt D.what₂.LL)) (h0 : RefMets Φ)
variable {hm h0}
namespace GlobalTheory.ShFam
theorem _root_.solution (O : Setup D) (P : PolDat O.s O.Φ O.met.hm O.met.h0) (h₁ : O.met.ab = P.ab) (h₂ : O.met.dir = P.dir)
    (h₃ : O.met.reg = P.reg) (h : O.Mb = mbarOf P) : O.MbIs := by
  rintro B - u r hu hr _ rfl - c
  rw [h, h₁, h₂, h₃, O.setB_eq]
  exact isComb_mbarOf P B hu hr c
end GlobalTheory.ShFam
