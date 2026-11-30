-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ.bil_subQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:01:55.615428+00:00
-- url     : https://prove2.me/submissions/20a1eabb-19b8-4a56-b77e-f62fb790af05

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
import Definitions.hex_28.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubstitutionBilinearFormTransform
import Theorems.hex_c2.hex_cf.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_eval_first_point_eq_rename
import Theorems.hex_8d.hex_dc.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_eval_second_point_eq_rename
import Theorems.hex_d9.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_coeff_xz_rename
import Theorems.hex_2b.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_const_side
import Theorems.hex_24.hex_34.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_BilQ_subst_one__c71dd5efa22d
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9e.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_coeff_subst_xz
import Theorems.hex_1b.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_degree_xz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] {d d' : ℕ}
local notation "eX" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eXv
local notation "eZ'" => ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.eZ
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
theorem _root_.solution {Qs : Fin d' → PS R 1 d} (hQ : ∀ i, MvPowerSeries.constantCoeff (Qs i) = 0)
    {f : PS R 2 d'} (hf : AxOne f) : bil (subQ Qs f) 1 1 = (linQ Qs).transpose * bil f 1 1 * linQ Qs := by
  classical
  have hσ : MvPowerSeries.HasSubst (fun p : Fin 2 × Fin d' => ev (n := 2) ![pt R d p.1] (Qs p.2)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (const_side hQ)
  have hA0 : MvPowerSeries.HasSubst (fun p : Fin 2 × Fin d' => (![0, pt R d' 0] : Fin 2 → Pt R 1 d') p.1 p.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun p => by
      obtain ⟨j, i⟩ := p
      fin_cases j
      · exact map_zero _
      · exact MvPowerSeries.constantCoeff_X _
  have hA1 : MvPowerSeries.HasSubst (fun p : Fin 2 × Fin d' => (![pt R d' 0, 0] : Fin 2 → Pt R 1 d') p.1 p.2) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun p => by
      obtain ⟨j, i⟩ := p
      fin_cases j
      · exact MvPowerSeries.constantCoeff_X _
      · exact map_zero _
  have h0 : ev (n := 1) ![0, pt R d' 0] (f - 1) = 0 := by
    unfold ev
    rw [MvPowerSeries.subst_sub hA0, subst_one' hA0]
    exact sub_eq_zero.2 hf.1
  have h1 : ev (n := 1) ![pt R d' 0, 0] (f - 1) = 0 := by
    unfold ev
    rw [MvPowerSeries.subst_sub hA1, subst_one' hA1]
    exact sub_eq_zero.2 hf.2
  ext a b
  have hdeg := ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.degree_xz a b
  have hn : (Finsupp.single ((0 : Fin 2), a) 1 + Finsupp.single ((1 : Fin 2), b) 1 : Fin 2 × Fin d →₀ ℕ) ≠ 0 := by
    intro e
    rw [e] at hdeg
    simp at hdeg
  have key := ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.coeff_subst_xz (f - 1) h0 h1 _ (const_side hQ) _ hdeg
  rw [MvPowerSeries.subst_sub hσ, subst_one' hσ, map_sub, MvPowerSeries.coeff_one, if_neg hn, sub_zero] at key
  show MvPowerSeries.coeff _ (subQ Qs f) = _
  refine key.trans ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
  have hl : (Finsupp.single ((0 : Fin 2), l) 1 + Finsupp.single ((1 : Fin 2), m) 1 : Fin 2 × Fin d' →₀ ℕ) ≠ 0 := by
    intro e
    have hd := ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.degree_xz l m
    rw [e] at hd
    simp at hd
  have e0 : ev (n := 2) ![pt R d ((0 : Fin 2), l).1] (Qs ((0 : Fin 2), l).2) = MvPowerSeries.rename (eX d) (Qs l) :=
    eval_first_point_eq_rename _
  have e1 : ev (n := 2) ![pt R d ((1 : Fin 2), m).1] (Qs ((1 : Fin 2), m).2) = MvPowerSeries.rename (eZ' d) (Qs m) :=
    eval_second_point_eq_rename _
  rw [map_sub, MvPowerSeries.coeff_one, if_neg hl, sub_zero, e0, e1, coeff_xz_rename]
  show _ = linQ Qs l a * bil f 1 1 l m * linQ Qs m b
  simp only [linQ, bil]
  ring
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.BilQ
