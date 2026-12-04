-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.regularAt_KY_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:42:58.622481+00:00
-- url     : https://prove2.me/submissions/c32b9dad-0b9b-4e9d-932a-fb551f921fe7

import Mathlib
import Definitions.hex_a2.hex_df.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContractsOfConstant
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Theorems.hex_ab.hex_77.Thm_GlobalTheory_ProjVar_Var_omega0_ne_zero
import Theorems.hex_9f.hex_99.Thm_GlobalTheory_ProjVar_Var_isDivOfForm_KY
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_64.hex_d7.Thm_GlobalTheory_Cartier_isFreeGen_formOf
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.CechPic GlobalTheory.Adelic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.QCoh
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] (Y : Var F)
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution {U : Y.X.Opens} {x : Y.X} (hx : x ∈ U) {ω : TopForm.FormsOn Y.str Y.dim U}
    (hω : TopForm.IsFrame ω) {f c : Y.Fn} (e : f • Y.omega0 = c • formOf U (gen_mem hx) ω) :
    Y.KY.RegularAt x f ↔ RegAt x c := by
  obtain ⟨g, hg⟩ := (isFreeGen_formOf (gen_mem hx) hω).2 Y.omega0
  replace hg : g • formOf U (gen_mem hx) ω = Y.omega0 := hg
  have h0 : g ≠ 0 := fun e => Y.omega0_ne_zero (by rw [← hg, e, zero_smul])
  rw [← hg, smul_smul] at e
  rw [(Y.isDivOfForm_KY U ω hω x hx (Units.mk0 g h0) hg.symm).regularAt_iff,
    ← (isFreeGen_formOf (gen_mem hx) hω).1 e]
  rfl
end GlobalTheory.ProjVar.Var
