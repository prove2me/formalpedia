-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeLocal.d_eq_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:04:56.117542+00:00
-- url     : https://prove2.me/submissions/96a00345-0173-456c-81cf-6149f5573b46

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_1c.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorDifferentialRepresentative
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_f3.hex_16.Thm_GlobalTheory_CatH_DSq_d_d
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_53.hex_69.Thm_GlobalTheory_CompanionTheory_ConeLocal_d_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CompanionTheory.CocProd
namespace GlobalTheory.CompanionTheory.ConeLocal
theorem _root_.solution {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R} {a b : IdF A} {n : ℕ}
    (f g : CH.Cn (CH.modF A) n) {c : CH.H (sq a b) n}
    (hf : CrystallineSemistableComparison.Pb.Rep a b (fun u => f u) c) (hg : CrystallineSemistableComparison.Pb.Rep a b (fun u => g u) c) :
    ∃ e : CH.Cn (CH.modF A) n, (∀ s, e s ∈ b.S _) ∧ CH.d _ n f = CH.d _ n g + CH.d _ n e := by
  obtain ⟨f', hf', rfl, hv⟩ := hf
  obtain ⟨g', hg', hc, hv'⟩ := hg
  have hB : f' - g' ∈ (CH.cx (sq a b)).B n := by
    have := (Submodule.Quotient.eq _).1 hc
    exact this
  cases n with
  | zero =>
    have h0 : f' - g' = 0 := hB
    refine ⟨f - g, fun s => ?_, ?_⟩
    · have e1 : (show sqM a b _ from f' s) = (show sqM a b _ from g' s) := congrFun (sub_eq_zero.1 h0) s
      have e2 := (hv s).symm.trans ((congrArg Subtype.val e1).trans (hv' s))
      have e3 : ∀ x y : A.obj (s.obj (Fin.last 0)), Ideal.Quotient.mk (b.S _) x = Ideal.Quotient.mk (b.S _) y → x - y ∈ b.S _ :=
        fun x y h => Ideal.Quotient.eq.1 h
      exact e3 _ _ e2
    · rw [map_sub]; abel
  | succ m =>
    obtain ⟨h', hh⟩ := hB
    have hl : ∀ s, ∃ t ∈ a.S _, Ideal.Quotient.mk (b.S _) t = (show sqM a b _ from h' s).1 := fun s =>
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 (show sqM a b _ from h' s).2
    choose l hl1 hl2 using hl
    let l' : CH.Cn (CH.modF A) m := fun s => l s
    refine ⟨f - g - CH.d _ m l', fun s => ?_, ?_⟩
    · have e0 := d_val h' (fun s => l s) (fun s => (hl2 s).symm) s
      have e1 : (show sqM a b _ from CH.d (sq a b) m h' s) =
          (show sqM a b _ from f' s) - (show sqM a b _ from g' s) := congrFun hh s
      rw [e1] at e0
      have e3 : ∀ x y z : A.obj (s.obj (Fin.last (m + 1))), Ideal.Quotient.mk (b.S _) x - Ideal.Quotient.mk (b.S _) y =
          Ideal.Quotient.mk (b.S _) z → x - y - z ∈ b.S _ := fun x y z h => by
        rw [← map_sub] at h
        exact Ideal.Quotient.eq.1 h
      refine e3 _ _ _ ?_
      rw [← hv, ← hv']
      exact e0
    · rw [map_sub, map_sub, CH.d_d]; abel
end GlobalTheory.CompanionTheory.ConeLocal
