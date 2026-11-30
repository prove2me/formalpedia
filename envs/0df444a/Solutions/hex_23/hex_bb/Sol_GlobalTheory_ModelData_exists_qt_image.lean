-- Prove2me | solution 1 for GlobalTheory.ModelData.exists_qt_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:36:37.596134+00:00
-- url     : https://prove2.me/submissions/fb4e7ca7-6512-4c76-b4e1-61b3a32377f9

import Mathlib
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsStrict
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_66.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationIsoCommInducedLabelMaps
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_44.hex_02.Thm_GlobalTheory_Ex_NumD_Hom_Rel_pow
import Theorems.hex_af.hex_7d.Thm_GlobalTheory_Ex_NumD_Hom_rel_existsUnique
import Theorems.hex_f5.hex_b3.Thm_GlobalTheory_Ex_NumD_Hom_rel_img
import Theorems.hex_e6.hex_84.Thm_GlobalTheory_Ex_NumD_Hom_rel_io
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
open GlobalTheory.ModelData
open GlobalTheory GlobalTheory.ModelData
namespace GlobalTheory.ModelData
theorem _root_.solution {O : Type} [CommRing O] {N N' : NumD O} (J : NumD.Iso N N') {k : ℕ} (p : N.QT k) :
    ∃ p' : N'.QT k, p'.1.1.toAdd = J.e p.1.1.toAdd ∧ J.Rel p.1.2 p'.1.2 := by
  have r := (TateInh.homOfIso J).rel_img p.1.2
  have r₁ := r.pow k
  rw [N.mem_QT.1 p.2] at r₁
  have r₂ := (TateInh.homOfIso J).rel_io p.1.1.toAdd
  exact ⟨⟨(Multiplicative.ofAdd (J.e p.1.1.toAdd), (TateInh.homOfIso J).img p.1.2),
    ((TateInh.homOfIso J).rel_existsUnique _).unique r₁ r₂⟩, rfl, r⟩
end GlobalTheory.ModelData
