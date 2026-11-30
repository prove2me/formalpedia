-- Prove2me | solution 1 for LateralTheory.E.H2CurveOrder.kumSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:12:58.982458+00:00
-- url     : https://prove2.me/submissions/06498f35-4784-4e86-8b30-50b2245ec697

import Definitions.hex_0d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumDeltaPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
import Definitions.hex_da.hex_a7.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPfGlue
import Definitions.hex_2e.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
import Definitions.hex_57.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPrimPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
import Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
import Theorems.hex_2d.hex_eb.Thm_LateralTheory_E_H2CurveOrder_post_nsmul
import Theorems.hex_4d.hex_a0.Thm_LateralTheory_E_H2CurveOrder_powGm_eq
import Theorems.hex_b2.hex_0b.Thm_LateralTheory_E_H2CurveOrder_muUnits
import Theorems.hex_8b.hex_47.Thm_LateralTheory_E_H2CurveOrder_kumSecSurj
import Theorems.hex_b8.hex_26.Thm_LateralTheory_E_H2CurveOrder_unit_of_over
import Theorems.hex_e6.hex_87.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_post_comp
import Theorems.hex_7f.hex_d4.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_sec_injective
import Theorems.hex_0b.hex_e6.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuPf_LeafKumMuSec_of
import Theorems.hex_86.hex_92.Thm_LateralTheory_E_H2CurveOrder_LeafKumSeqPf_kumSC_shortExact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder
open LateralTheory.E.E4 LeafKumSeqPf KummerH0Surjection
namespace LateralTheory.E.H2CurveOrder
theorem _root_.solution : LateralTheory.E.LeafKumDeltaPf.LeafKumSeq := by
  intro hy q _ Ω _ _ hq C c hc
  have hA7 : A7 := hy.2.2.2.2.2.1
  have hA8 : A8 := hy.2.2.2.2.2.2.1
  have hA10 : A10 := hy.2.2.2.2.2.2.2.2.1
  obtain ⟨a, ha0⟩ := LeafKumMuPf.LeafKumMuSec_of muUnits q Ω hq
  have ha := hA10 ℤ (sch.obj C) a (fun U ⟨x⟩ => ha0 U ⟨(show U ⟶ C from x) ≫ c⟩) 2
  have hβ := hA10 ℤ (sch.obj C) (kumM q) (fun U ⟨x⟩ =>
    ⟨sec_injective _ U, kumSecSurj q U (unit_of_over q hq ((show U ⟶ C from x) ≫ c))⟩) 1
  set K := (chains ℤ).obj (sch.obj C) with hK
  obtain ⟨z, hz⟩ := hA7 ℤ (kumSC q) (kumSC_shortExact q)
  obtain ⟨_, hex1, hex2⟩ := hz K 1
  have hR := hA8 ℤ (ZMod q) (Int.castRingHom (ZMod q)) (sch.obj C) (tw q 1) 2
  let P := AddEquiv.ofBijective (HK.post ℤ K (kumM q) 1) hβ
  let A := AddEquiv.ofBijective (HK.post ℤ K a 2) ha
  let Rr := AddEquiv.ofBijective (restrH (Int.castRingHom (ZMod q)) (sch.obj C) (tw q 1) 2) hR
  let T : Ht q (sch.obj C) 2 1 ≃+ HK ℤ K (kumSC q).X₁ (1 + 1) := Rr.trans A
  let ex : HK ℤ K (kumSC q).X₃ 1 →+ HK ℤ K (kumSC q).X₁ (1 + 1) := HK.ext ℤ K z 1 (1 + 1) rfl
  let fm : HK ℤ K (kumSC q).X₁ (1 + 1) →+ HK ℤ K Gm 2 := HK.post ℤ K (kumSC q).f (1 + 1)
  let gm : HK ℤ K Gm 1 →+ HK ℤ K (kumSC q).X₃ 1 := HK.post ℤ K (kumSC q).g 1
  have e1 : Function.Exact gm ex := hex1
  have e2 : Function.Exact ex fm := hex2
  have hpg : ∀ w, P (gm w) = q • w := by
    intro w
    refine (post_comp ℤ K (kumSC q).g (kumM q) 1 w).symm.trans ?_
    have : (kumSC q).g ≫ kumM q = q • 𝟙 Gm := (cokernel.π_desc _ _ _).trans (powGm_eq q)
    rw [this]
    exact post_nsmul K Gm q 1 w
  refine ⟨T.symm.toAddMonoidHom.comp (ex.comp P.symm.toAddMonoidHom), fm.comp T.toAddMonoidHom, ?_, ?_⟩
  · intro y
    change T.symm (ex (P.symm y)) = 0 ↔ _
    rw [AddEquiv.map_eq_zero_iff, e1]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, by rw [← hpg, hw, AddEquiv.apply_symm_apply]⟩
    · rintro ⟨w, rfl⟩
      exact ⟨w, by rw [← hpg, AddEquiv.symm_apply_apply]⟩
  · intro x
    change fm (T x) = 0 ↔ ∃ y, T.symm (ex (P.symm y)) = x
    rw [e2]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨P w, by rw [AddEquiv.symm_apply_apply, hw, AddEquiv.symm_apply_apply]⟩
    · rintro ⟨y, rfl⟩
      exact ⟨P.symm y, (T.apply_symm_apply _).symm⟩
end LateralTheory.E.H2CurveOrder
