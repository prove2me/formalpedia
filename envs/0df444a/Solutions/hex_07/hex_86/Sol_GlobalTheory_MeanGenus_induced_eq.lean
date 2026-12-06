-- Prove2me | solution 1 for GlobalTheory.MeanGenus.induced_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:48:13.845696+00:00
-- url     : https://prove2.me/submissions/da07607c-6a82-42ef-b5d1-0cdd09d3baef

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRepsOfFinite
import Definitions.hex_8a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameMiddleConjugateUnipotentStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLatticeStatement
import Definitions.hex_f4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMean
import Theorems.hex_d0.hex_98.Thm_GlobalTheory_MeanGenus_stab_X
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_6b.Thm_GlobalTheory_powGr_mk_eq_mk
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MeanGenus
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
  (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
namespace GlobalTheory.MeanGenus
theorem _root_.solution {γ g} (hγ : γ ∈ stabF D F0) (h : Induces F0 γ g) (x : perpS (VS D) F0.X)
    (hx : γ x.1 ∈ perpS (VS D) F0.X) :
    quotEquiv he hz hT (hat g ((quotEquiv he hz hT).symm (Submodule.Quotient.mk x))) =
      Submodule.Quotient.mk ⟨γ x.1, hx⟩ := by
  obtain ⟨p, hp⟩ : ∃ p, (quotEquiv he hz hT).symm (Submodule.Quotient.mk x) = p := ⟨_, rfl⟩
  have hp' : quotEquiv he hz hT p = Submodule.Quotient.mk x := by
    rw [← hp]
    exact Equiv.apply_symm_apply _ _
  rw [hp]
  have h1 : sumMap D F0 p - x.1 ∈ F0.X :=
    mk_eq_mk.1 (show (Submodule.Quotient.mk ⟨sumMap D F0 p, mem_perpS.2 (sumMap_orth he p)⟩ : WbQ D F0) =
      Submodule.Quotient.mk x from hp')
  show (Submodule.Quotient.mk ⟨sumMap D F0 (hat g p), mem_perpS.2 (sumMap_orth he (hat g p))⟩ : WbQ D F0) =
    Submodule.Quotient.mk ⟨γ x.1, hx⟩
  rw [mk_eq_mk]
  have h2 := h p
  have h3 : γ (sumMap D F0 p - x.1) ∈ F0.X := (stab_X hγ).2 h1
  have h4 : sumMap D F0 (hat g p) - γ x.1 =
      γ (sumMap D F0 p - x.1) - (γ (sumMap D F0 p) - sumMap D F0 (hat g p)) := by
    rw [map_sub]
    abel
  rw [h4]
  exact F0.X.sub_mem h3 h2
end GlobalTheory.MeanGenus
