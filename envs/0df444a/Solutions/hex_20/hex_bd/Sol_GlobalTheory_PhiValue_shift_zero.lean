-- Prove2me | solution 1 for GlobalTheory.PhiValue.shift_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:58:37.57912+00:00
-- url     : https://prove2.me/submissions/fc2c7067-f57a-4c7a-91dc-25ac5b2d04e1

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_7b.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_OneCHyp
import Definitions.hex_a1.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_JetLemmaStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_7d.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_IsUnivChart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Theorems.hex_80.hex_f3.Thm_GlobalTheory_PhiValue_exists_finite
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_08.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_PeriodicValuation_all_of_periodic
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_72.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_isSmul_iff
import Theorems.hex_3c.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiFun_of_globalFns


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PhiValue
open ReciprocityTheory.ChartRestriction.G.DVR.TWM ReciprocityTheory.ChartRestriction.G.DVR.TWO ReciprocityTheory.ChartRestriction.G.DVR.SectionScalarValuation ReciprocityTheory.ChartRestriction.G.DVR.QForm ReciprocityTheory.ChartRestriction.G.DVR.PeriodicValuation
namespace GlobalTheory.PhiValue
theorem _root_.solution (hL : Laws) (hUU : UUStatement)
    (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ϖ : V) (hϖ : Irreducible ϖ)
    (D : DegData V (maximalIdeal V)) (Q : D.toPre.X → ℤ) (hQ : IsQ D.toPre ϖ Q)
    (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing V) F] (v : AddValuation F (WithTop ℚ))
    (hv : ValOver ϖ F v) (k : ℕ) (hk : 1 ≤ k) (p : QkPt D.toPre F k)
    (w : LB.Gen (LB.LinComb D.toPre.P.L (DegPre.lineφ D.toPre F p.g.b) (DegPre.lineε k))) (hw : w.IsGen)
    (ζ : F) (hfin : FinOrd D F k p w ζ) (c : ℚ)
    (hc : ∀ s t s' : Fam D.toPre F k, PhiRel D.toPre F k p w s t → Fam.IsSmul D.toPre F ζ t s' →
      ∀ r : ℚ, NuGe D Q F v k s r ↔ NuGe D Q F v k s' (r + c)) : c = 0 := by
  obtain ⟨s, hs0, hs1⟩ := exists_finite hUU V ϖ hϖ D Q hQ F v hv k hk
  obtain ⟨Φ, hΦ⟩ := phiFun_of_globalFns hL.globalFns V (maximalIdeal V) D F k hk p w hw
  let U : Fam D.toPre F k → Fam D.toPre F k := fun x => ζ • Φ x
  have hstep : ∀ x r, NuGe D Q F v k x r ↔ NuGe D Q F v k (U x) (r + c) := fun x r =>
    hc x (Φ x) (U x) ((hΦ x (Φ x)).2 rfl) ((ReciprocityTheory.ChartRestriction.G.DVR.isSmul_iff ζ (Φ x) (U x)).2 rfl) r
  obtain ⟨M, hM1, hM⟩ := hfin
  have hcyc : ∀ x, U^[M] x = x := by
    intro x
    have h := hM (fun i => U^[i.val] x) (fun i => Φ (U^[i.val] x)) (fun i =>
      ⟨(hΦ _ _).2 rfl, (ReciprocityTheory.ChartRestriction.G.DVR.isSmul_iff ζ _ _).2 (by
        show U^[i.val + 1] x = ζ • Φ (U^[i.val] x)
        rw [Function.iterate_succ_apply'])⟩)
    exact ReciprocityTheory.ChartRestriction.G.DVR.fam_ext fun α j => h α j
  have hiter : ∀ (n : ℕ) (x : Fam D.toPre F k) (r : ℚ),
      NuGe D Q F v k x r ↔ NuGe D Q F v k (U^[n] x) (r + n * c) := by
    intro n
    induction n with
    | zero => intro x r; simp
    | succ n ih =>
      intro x r
      have e : r + ((n + 1 : ℕ) : ℚ) * c = r + n * c + c := by push_cast; ring
      rw [ih x r, hstep (U^[n] x) (r + n * c), ← e, Function.iterate_succ_apply']
  have hmono : ∀ r r' : ℚ, r' ≤ r → NuGe D Q F v k s r → NuGe D Q F v k s r' :=
    fun r r' h hs => NuGe.mono (h := hs) (hr := h)
  by_contra hc0
  have hd : (M : ℚ) * c ≠ 0 := mul_ne_zero (by exact_mod_cast (show M ≠ 0 by omega)) hc0
  have hper : ∀ r, NuGe D Q F v k s r ↔ NuGe D Q F v k s (r + M * c) := fun r => by
    have := hiter M s r
    rw [hcyc s] at this
    exact this
  exact hs1 (all_of_periodic hmono hd hper 0 1 hs0)
end GlobalTheory.PhiValue
