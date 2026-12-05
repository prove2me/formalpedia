-- Prove2me | solution 1 for GlobalTheory.FunObj.GivenAdm.row_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T22:48:30.169197+00:00
-- url     : https://prove2.me/submissions/6e6c43e3-7843-4e55-94a8-9048cc6d78d4

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_b4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderMemAndPlaceAboveEqOfMem
import Theorems.hex_43.hex_6f.Thm_GlobalTheory_FunObj_GivenAdm_invT_mem_glLatCong
import Theorems.hex_3b.hex_bb.Thm_GlobalTheory_FunObj_GivenAdm_gdet_mem_unitCong
import Theorems.hex_e9.hex_0d.Thm_GlobalTheory_FunObj_GivenAdm_indicator_cosets_mul
import Theorems.hex_5e.hex_2e.Thm_GlobalTheory_FunObj_GivenAdm_chi_condLE
import Theorems.hex_be.hex_72.Thm_GlobalTheory_FunObj_GivenAdm_intM_coord
import Theorems.hex_4a.hex_a0.Thm_GlobalTheory_FunObj_GivenAdm_givenLevel_open
import Theorems.hex_04.hex_ca.Thm_GlobalTheory_FunObj_GivenAdm_edgeFactor_eq
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.GivenAdm
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw
  GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {μ₀ : T}
variable {G : GridData L sc} {t : T} {w : Pl D.host.E}
variable (B : Frames G) (Φ : G.Datum)
namespace GlobalTheory.FunObj.GivenAdm
theorem _root_.solution (hL : L.Is μ₀) (hw : w ∈ locPl G t) (g : (locGrid G t w).VertexGroup)
    (hg : ∀ Y, g Y ∈ givenLevel G t w Y) (i : ℕ) (hi : i < D.R.m) (x : (locGrid G t w).Args) :
    (locGrid G t w).edgeFactor .one g (.ex i 0) * givenDatum t w B Φ (.ex i 0) ((locGrid G t w).moveArgs .one g x _) =
      givenDatum t w B Φ (.ex i 0) (x _) := by
  have h0 : ∀ l, g (l, 0) ∈ glLatCong (unifAt w ^ cosExp G w) (SplitFlip.stdLat (Kw w) _) := fun l => by
    have := hg (l, 0)
    rwa [givenLevel] at this
  have hc : ∀ l, (locGrid G t w).blockChar (.ex i 0) (gdet (g (l, 0))) = 1 := fun l =>
    chi_condLE hw (by change 1 ≤ D.R.m - i; omega) (Nat.sub_le _ _) _ (gdet_mem_unitCong (h0 l))
  rw [edgeFactor_eq fun Y => (givenLevel_open hL hw Y).2 (hg Y), hc, hc, inv_one, Units.val_one, one_mul, one_mul,
    givenDatum, dif_pos hi]
  exact indicator_cosets_mul (intM_coord B hL hi) (inv_mem (invT_mem_glLatCong (h0 _))) (invT_mem_glLatCong (h0 _)) _
end GlobalTheory.FunObj.GivenAdm
