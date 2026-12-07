-- Prove2me | solution 1 for GlobalTheory.OrdLoc.rtPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:19:41.859471+00:00
-- url     : https://prove2.me/submissions/250d085f-17ce-4e38-b4cf-99383dd207bc

import Mathlib
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_e0.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_SaturatedOrdinaryIdealCutsOutCrystallineLocusStatement
import Definitions.hex_fa.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PtCont
import Definitions.hex_38.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_RtPoints
import Theorems.hex_dc.hex_87.Thm_GlobalTheory_T_saturatedOrdinaryIdeal_cuts_out_crystalline_locus
import Theorems.hex_d6.hex_69.Thm_UpperTheory_V_Loc_ptCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
namespace GlobalTheory.OrdLoc
theorem _root_.solution : LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ) (B : Type) [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [Algebra O B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] O B] [IsScalarTower ℤ_[l] ℚ_[l] B] (r : GQ l →* GG 3 B), GlobalTheory.OrdLoc.On D U r → (∀ a b, QCont l fun g => (r g).mat a b) ∧ D.IsLCr r := by
  intro hP l _ O _ _ _ _ _ _ _ D U B _ _ _ _ _ _ _ r hr
  obtain ⟨f, rfl, hf⟩ := hr
  have hle : GlobalTheory.OrdLoc.Icr D U ≤ GlobalTheory.OrdLoc.It D U := le_sInf fun P hP => hP.1.1.2
  have hY : GlobalTheory.OrdLoc.IY D U ≤ RingHom.ker f :=
    (Ideal.le_radical.trans hle).trans hf
  have hC : ∀ a b, QCont l fun g => (push f U.r.hom g).mat a b := fun a b =>
    (ptCont (l := l) U.R B f).1 (GQ l) (fun g => (U.r.hom g).mat a b) (U.r.cont a b)
  exact ⟨hC, (GlobalTheory.T.saturatedOrdinaryIdeal_cuts_out_crystalline_locus hP D U).1 B f hY⟩
end GlobalTheory.OrdLoc
